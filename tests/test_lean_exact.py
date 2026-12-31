"""lean exact: safety scanner, import closure, sandbox profile, folding and the exact-vs-text comparison."""

from __future__ import annotations

import argparse
import http.server
import os
import random
import re
import shutil
import signal
import subprocess
import threading
import time
from pathlib import Path
from typing import Any

import pytest

from principia import leanexact as X, leanfiles as L


@pytest.fixture(autouse=True)
def _no_live_ledger(monkeypatch: pytest.MonkeyPatch) -> None:
    """Snapshot builds consult the live ledger index; tests that want one set it."""
    monkeypatch.setattr(X, "live_files", list)


CLEAN = """import Mathlib
import Collatz.Community.Ledger.Base

/-- a docstring that mentions #eval, IO.println, unsafe and macro_rules -/
theorem foo (h' : 1 = 1) : True := by
  -- run_cmd in a comment is fine
  have s : String := "#eval IO.Process.spawn"
  have c : Char := 'x'
  trivial

#print axioms foo
#check foo
"""


@pytest.mark.parametrize(
    "line,reason",
    [
        ("#eval 1 + 1", "#eval"),
        ("#exec foo", "#exec"),
        ("#guard_msgs in #check 1", "#guard_msgs"),
        ("run_cmd pure ()", "run_cmd"),
        ("run_elab pure ()", "run_elab"),
        ("run_meta pure ()", "run_meta"),
        ("initialize foo : IO.Ref Nat ← IO.mkRef 0", "initialize"),
        ("builtin_initialize pure ()", "builtin_initialize"),
        ("unsafe def f : Nat := 0", "unsafe"),
        ('@[extern "c_fn"] opaque f : Nat', "extern"),
        ("@[implemented_by g] def f : Nat := 0", "implemented_by"),
        ("theorem t : 2 + 2 = 4 := by native_decide", "native_decide"),
        ("def f : IO Unit := pure ()", "IO"),
        ('def f := IO.FS.writeFile "x" "y"', "IO."),
        ('def f := System.FilePath.mk "x"', "System."),
        ('elab "foo" : term => pure (Lean.mkNatLit 0)', "elab"),
        ("elab_rules : term | `(foo) => pure default", "elab_rules"),
        ('macro "foo" : term => `(0)', "macro"),
        ("macro_rules | `(foo) => `(0)", "macro_rules"),
        ('syntax "foo" : term', "syntax"),
        ('local notation "ℓ" => 3', "notation"),
        ('infixl:65 " +++ " => HAppend.hAppend', "infixl"),
        ("open Lean Elab in def f : CommandElabM Unit := pure ()", "CommandElabM"),
        ("def f : Lean.Meta.MetaM Unit := pure ()", "Lean.Meta."),
        ("def «weird name» := 0", "guillemet identifier"),
        ("import Erdos.Foo", "import Erdos.Foo"),
        ("import Erdos1135Evil.Foo", "import Erdos1135Evil.Foo"),
        ("public import Lean", "unusual import form"),
        ("import\n  Lean", "unusual import form"),
        ("import Lean", "import Lean"),
        ("import Batteries.Data.List", "import Batteries.Data.List"),
    ],
)
def test_scan_planted_positive(line: str, reason: str) -> None:
    assert reason in X.scan(CLEAN + "\n" + line + "\n")


def test_scan_clean_negative() -> None:
    assert X.scan(CLEAN) == []


@pytest.mark.parametrize(
    "text",
    [
        'def s := "a \\" #eval still a string"\n',  # escaped quote inside a string
        "/- outer /- nested #eval -/ still comment run_cmd -/\ntheorem t : True := trivial\n",
        "theorem t (x' y'' : Nat) : x' = x' := rfl\n",  # primes are not char literals
        "def c : Char := '\\n'\n",
        "import Challenge\nimport Mathlib.Tactic\n",
        "import Erdos1135.ND.Foo\nimport Erdos1135.Basic\n",
    ],
)
def test_scan_lexer_negatives(text: str) -> None:
    assert X.scan(text) == []


def test_scan_code_after_string_with_dashes() -> None:
    # `--` inside a string must not hide the code after it on the same line
    assert "#eval" in X.scan('def s := "--"\n#eval s\n')
    assert "#eval" in X.scan('def s := "--" #eval s\n')


def test_blank_code_keeps_lines() -> None:
    t = 'a /- x\ny -/ b "s\nt" c -- d\ne'
    b = X.blank_code(t)
    assert b.count("\n") == t.count("\n") and len(b) == len(t)
    assert b.split() == ["a", "b", "c", "e"]


def _index(
    tmp: Path, monkeypatch: pytest.MonkeyPatch, files: dict[str, str]
) -> list[dict[str, Any]]:
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp / "data"))
    idx = [
        {"path": p, "sha": f"sha{i}", "size": len(t), "sorries": 0, "updated_at": 1}
        for i, (p, t) in enumerate(files.items())
    ]
    for f, t in zip(idx, files.values()):
        lp = L.local_path(f)
        lp.parent.mkdir(parents=True, exist_ok=True)
        lp.write_text(t)
    return idx


def test_closure_skips_transitively(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    files = {
        "Collatz/A.lean": "import Mathlib\ntheorem a : True := trivial\n",
        "Collatz/Bad.lean": "import Mathlib\n#eval 1\n",
        "Collatz/Ext.lean": "import Erdos.Foo\n",
        "Collatz/B.lean": "import Collatz.A\nimport Collatz.Bad\n",
        "Collatz/C.lean": "import Collatz.Ext\n",
        "Collatz/D.lean": "import Collatz.A\nimport Collatz.Missing\n",
        "Collatz/Top.lean": "import Collatz.A\n",
    }
    idx = _index(tmp_path, monkeypatch, files)
    cl = X.closure(
        ["Collatz.B", "Collatz.C", "Collatz.D", "Collatz.Top"], idx, fetch=False
    )
    assert cl["order"] == ["Collatz.A", "Collatz.Top"]  # dependencies first
    sk = cl["skipped"]
    assert sk["Collatz.Bad"] == ["#eval"]
    assert sk["Collatz.B"] == ["imports skipped Collatz.Bad"]
    assert sk["Collatz.Ext"] == ["import Erdos.Foo"]
    assert sk["Collatz.C"] == ["imports skipped Collatz.Ext"]
    assert sk["Collatz.Missing"] == ["not in the ledger index"]
    assert sk["Collatz.D"] == ["imports skipped Collatz.Missing"]
    assert cl["external"] == ["Mathlib"]


def test_closure_cycle(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    idx = _index(
        tmp_path,
        monkeypatch,
        {
            "Collatz/P.lean": "import Collatz.Q\n",
            "Collatz/Q.lean": "import Collatz.P\n",
        },
    )
    cl = X.closure(["Collatz.P"], idx, fetch=False)
    assert cl["order"] == [] and set(cl["skipped"]) == {"Collatz.P", "Collatz.Q"}


# ---------------------------------------------------------------- sandbox
def test_profile_text(tmp_path: Path) -> None:
    p = X.sandbox_profile(tmp_path / "b")
    assert (
        "(deny network*)" in p and "(deny default)" in p and "(deny mach-lookup)" in p
    )
    allows = [ln for ln in p.splitlines() if ln.startswith("(allow file-write")]
    assert len(allows) == 2 and '"/dev/null"' in allows[1]
    assert str(Path(str(tmp_path)).resolve() / "b") in allows[0]


def test_profile_quotes_paths() -> None:
    assert '\\"' in X.sandbox_profile(Path('/tmp/we"ird'))


needs_sandbox = pytest.mark.skipif(
    not Path("/usr/bin/sandbox-exec").exists(), reason="macOS sandbox-exec only"
)


def test_closure_follows_erdos1135(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    idx = _index(
        tmp_path,
        monkeypatch,
        {
            "Erdos1135/Ok.lean": "import Mathlib\n",
            "Erdos1135/Bad.lean": "import Mathlib\n#eval 1\n",
            "Collatz/A.lean": "import Erdos1135.Ok\n",
            "Collatz/B.lean": "import Erdos1135.Bad\n",
        },
    )
    cl = X.closure(["Collatz.A", "Collatz.B"], idx, fetch=False)
    assert cl["order"] == ["Erdos1135.Ok", "Collatz.A"]
    assert cl["skipped"]["Erdos1135.Bad"] == ["#eval"]  # same scan, transitively
    assert cl["skipped"]["Collatz.B"] == ["imports skipped Erdos1135.Bad"]


def _serve() -> tuple[http.server.HTTPServer, str]:
    class Quiet(http.server.SimpleHTTPRequestHandler):
        def log_message(self, format: str, *args: Any) -> None:
            pass

    srv = http.server.HTTPServer(("127.0.0.1", 0), Quiet)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return srv, f"http://127.0.0.1:{srv.server_port}/"


@needs_sandbox
def test_sandbox_blocks_write_and_network(tmp_path: Path) -> None:
    b = tmp_path / "build"
    b.mkdir()
    srv, url = _serve()
    try:
        ok = subprocess.run(X.sandboxed(["/usr/bin/touch", str(b / "in")], b))
        bad = subprocess.run(
            X.sandboxed(["/usr/bin/touch", str(tmp_path / "out")], b),
            capture_output=True,
        )
        net = subprocess.run(
            X.sandboxed(["/usr/bin/curl", "-s", "-m", "3", url], b), capture_output=True
        )
        ctl = subprocess.run(["/usr/bin/curl", "-s", "-m", "3", "-o", "/dev/null", url])
        probe = ["/usr/bin/curl", "-s", "-m", "3", "-o", "/dev/null", url]
        # curl also wants /etc (openssl.cnf)
        allow = _plus(probe, b, "(allow network*)", Path("/etc"))
        back = subprocess.run(allow, capture_output=True)
    finally:
        srv.shutdown()
        srv.server_close()
    assert ok.returncode == 0 and (b / "in").exists()
    assert bad.returncode != 0 and not (tmp_path / "out").exists()
    assert net.returncode != 0
    assert ctl.returncode == 0  # the server was reachable without the sandbox
    assert back.returncode == 0  # and it is the network rule that stops it


def _run(cmd: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd, capture_output=True, text=True, timeout=20, stdin=subprocess.DEVNULL
    )


def _plus(cmd: list[str], build: Path, rule: str, *reads: Path) -> list[str]:
    """The sandboxed command with one rule added back: shows which rule was stopping the probe."""
    argv = X.sandboxed(cmd, build, reads)
    argv[2] += "\n" + rule
    return argv


@needs_sandbox
@pytest.mark.parametrize(
    "target",
    [["/bin/echo", "hi"], ["/bin/sh", "-c", "echo hi"], ["/usr/bin/open", "-h"]],
    ids=["echo", "sh", "open"],  # `open -h` only prints usage
)
def test_sandbox_blocks_exec(tmp_path: Path, target: list[str]) -> None:
    probe = ["/usr/bin/env", *target]  # env execs without forking
    denied = "Operation not permitted"
    assert denied not in _run(probe).stderr  # control
    r = _run(X.sandboxed(probe, tmp_path))
    assert r.returncode != 0 and denied in r.stderr and "Usage" not in r.stderr


@needs_sandbox
def test_sandbox_blocks_fork(tmp_path: Path) -> None:
    probe = ["/bin/bash", "-c", "(exit 0) && echo forked"]
    assert "forked" in _run(probe).stdout
    assert "forked" not in _run(X.sandboxed(probe, tmp_path)).stdout
    assert "forked" in _run(_plus(probe, tmp_path, "(allow process-fork)")).stdout


MACH_PROBE = """#include <mach/mach.h>
#include <servers/bootstrap.h>
int main(int argc, char **argv) {
    mach_port_t port = 0;
    return bootstrap_look_up(bootstrap_port, argv[1], &port) != KERN_SUCCESS;
}
"""


@needs_sandbox
def test_sandbox_blocks_mach_lookup(tmp_path: Path) -> None:
    src, exe = tmp_path / "m.c", tmp_path / "m"
    src.write_text(MACH_PROBE)
    cc = os.environ.get("CC", "cc")
    if not shutil.which(cc) or _run([cc, "-O2", "-o", str(exe), str(src)]).returncode:
        pytest.skip("no C compiler")
    build = tmp_path / "build"
    # LaunchServices: what `open` asks to fetch a URL on the caller's behalf
    probe = [str(exe), "com.apple.coreservices.launchservicesd"]
    assert _run(probe).returncode == 0  # control
    assert _run(X.sandboxed(probe, build)).returncode == 1
    assert _run(_plus(probe, build, "(allow mach-lookup)")).returncode == 0


SECRETS = (
    "home/.ssh/dummy",
    "home/.config/principia/dummy",
    "home/.aws/dummy",
    "home/.gnupg/dummy",
    "home/Library/Keychains/dummy",
    "home/.netrc",
    "repo/log/dummy",
    "repo/principia.toml",
    "repo/sub/prod.env",
)


@needs_sandbox
@pytest.mark.parametrize("secret", SECRETS)
def test_sandbox_blocks_secret_reads(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, secret: str
) -> None:
    """Planted dummies under a fake HOME and repo, inside a readable dir: only the deny rules can stop the read."""
    monkeypatch.setenv("HOME", str(tmp_path / "home"))
    monkeypatch.setattr(X.paths, "ROOT", tmp_path / "repo")
    monkeypatch.setattr(X.paths, "data_root", lambda: tmp_path / "repo")
    f, plain = tmp_path / secret, tmp_path / "plain"
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text("dummy\n")
    plain.write_text("ok\n")
    b = tmp_path / "build"
    assert _run(["/bin/cat", str(f)]).returncode == 0  # control
    assert _run(X.sandboxed(["/bin/cat", str(plain)], b, [tmp_path])).returncode == 0
    r = _run(X.sandboxed(["/bin/cat", str(f)], b, [tmp_path]))
    assert r.returncode != 0 and "Operation not permitted" in r.stderr


@needs_sandbox
def test_sandbox_reads_are_an_allowlist(tmp_path: Path) -> None:
    f = tmp_path / "elsewhere"
    f.write_text("dummy\n")
    b = tmp_path / "build"
    assert _run(X.sandboxed(["/bin/cat", str(f)], b)).returncode != 0
    assert _run(X.sandboxed(["/bin/cat", str(f)], b, [tmp_path])).returncode == 0
    # the data volume's second name must not get past the deny rules via the /System read root
    alias = Path("/System/Volumes/Data" + os.path.realpath(f))
    if alias.exists():
        assert _run(["/bin/cat", str(alias)]).returncode == 0
        assert _run(X.sandboxed(["/bin/cat", str(alias)], b)).returncode != 0


def test_secret_paths_cover_the_real_home() -> None:
    home = Path.home()
    p = X.sandbox_profile(Path("/tmp/b"))
    for n in (".ssh", ".config", ".aws", ".gnupg", "Library/Keychains", ".netrc"):
        assert f'(deny file-read* (subpath "{os.path.realpath(home / n)}"))' in p


@needs_sandbox
@pytest.mark.skipif(not X.lean_bin().exists(), reason="no local Lean toolchain")
def test_sandbox_lean_probe(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(X, "USAGE_LOG", tmp_path / "usage.log")
    srv, url = _serve()
    try:
        r = X.sandbox_selftest(tmp_path / "build", tmp_path, url)
        c = X.sandbox_selftest(
            tmp_path / "build2", tmp_path / "build2", url, sandbox=False
        )
    finally:
        srv.shutdown()
        srv.server_close()
    assert r["write_outside"].startswith("denied") and r["outside_exists"] == "False"
    assert r["write_inside"] == "ok"
    assert not r["net"].endswith("code=200")
    assert r["exec"].startswith("denied") and r["read"].startswith("denied")
    assert c["write_outside"] == "ok" and c["net"].endswith(
        "code=200"
    )  # control: the probe itself works
    assert c["exec"] == "ok exit=0" and c["read"] == "ok"
    assert "sandbox=1" in (tmp_path / "usage.log").read_text()


def test_lean_path_no_lake(tmp_path: Path) -> None:
    (tmp_path / ".lake" / "packages" / "mathlib").mkdir(parents=True)
    lp = X.lean_path(tmp_path / "b", tmp_path).split(":")
    assert lp[0] == str(tmp_path / "b") and lp[1].endswith(
        "mathlib/.lake/build/lib/lean"
    )


def test_extractor_source_imports() -> None:
    s = X.extractor_source(["Collatz.A", "Collatz.B"])
    assert (
        s.startswith("import Lean\nimport Collatz.A\nimport Collatz.B\n")
        and "getUsedConstants" in s
    )


# ---------------------------------------------------------------- folding and comparison
OUT = "\n".join(
    [
        "noise",
        "D\tCollatz.foo\tCollatz.A\ttheorem\t0\t12\tCollatz.foo.proof_1 Collatz.bar",
        "D\tCollatz.foo.proof_1\tCollatz.A\ttheorem\t1\t3\tCollatz.baz Collatz.foo.proof_1",
        "D\tCollatz.bar\tCollatz.A\tdef\t0\t1\t",
        "D\tCollatz.baz\tCollatz.A\tdef\t0\t0\t_private.Collatz.A.0.Collatz.hid",
        "D\t_private.Collatz.A.0.Collatz.hid\tCollatz.A\tdef\t0\t0\t",
        "D\tCollatz.S.mk\tCollatz.B\tctor\t0\t0\t",
        "D\tCollatz.useS\tCollatz.B\ttheorem\t0\t0\tCollatz.S.mk Collatz.bar",
    ]
)


def test_fold_inlines_internal_and_private() -> None:
    g = X.fold(X.parse_extract(OUT))
    assert "Collatz.foo.proof_1" not in g
    assert g["Collatz.foo"]["uses"] == ["Collatz.bar", "Collatz.baz"]
    assert g["Collatz.foo"]["mathlib"] == 12
    assert g["Collatz.baz"]["uses"] == ["Collatz.hid"] and "Collatz.hid" in g


def test_compare_text_precision_recall() -> None:
    exact = {
        "compiled": ["Collatz.A", "Collatz.B"],
        "nodes": X.fold(X.parse_extract(OUT)),
    }
    nodes = {
        q: {"q": q, "path": p}
        for q, p in [
            ("Collatz.foo", "Collatz/A.lean"),
            ("Collatz.bar", "Collatz/A.lean"),
            ("Collatz.baz", "Collatz/A.lean"),
            ("Collatz.hid", "Collatz/A.lean"),
            ("Collatz.S", "Collatz/B.lean"),
            ("Collatz.useS", "Collatz/B.lean"),
            ("Collatz.other", "Collatz/Z.lean"),
        ]
    }
    text = {
        "nodes": nodes,
        "edges": {
            "Collatz.foo": ["Collatz.bar", "Collatz.hid"],  # one right, one false
            "Collatz.useS": ["Collatz.S"],  # S.mk maps to S
            "Collatz.other": ["Collatz.foo"],  # not a compiled file: ignored
        },
    }
    r = X.compare_text(exact, text)
    # exact: foo->bar, foo->baz, baz->hid, useS->S, useS->bar
    assert r["exact_edges"] == 5 and r["text_edges"] == 3 and r["shared"] == 2
    assert r["precision"] == pytest.approx(2 / 3) and r["recall"] == pytest.approx(
        2 / 5
    )
    assert ("Collatz.foo", "Collatz.hid") in r["text_only"]


def test_reach_and_module_decls() -> None:
    g = X.fold(X.parse_extract(OUT))
    assert X.reach(g, {"Collatz.useS"}) == {
        "Collatz.useS",
        "Collatz.S.mk",
        "Collatz.bar",
    }
    assert X.module_decls(g, "Collatz.B") == {"Collatz.S.mk", "Collatz.useS"}


@needs_sandbox
@pytest.mark.skipif(not X.lean_bin().exists(), reason="no local Lean toolchain")
def test_compile_and_extract_end_to_end(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Regressions of 21 Dec: lean refused sources outside its cwd (needs --root), and the extractor did not
    elaborate (`" ".join`). Two tiny modules, compiled and extracted for real under the sandbox."""
    monkeypatch.setattr(X, "USAGE_LOG", tmp_path / "usage.log")
    src, bdir = tmp_path / "src", tmp_path / "build"
    texts = {
        "Collatz.A": "namespace Collatz\ndef base (n : Nat) : Nat := n + 1\nstructure Pt where\n  x : Nat\nend Collatz\n",
        "Collatz.B": "import Collatz.A\nnamespace Collatz\ntheorem useBase : base 1 = 2 := by simp [base]\n"
        "def mkPt : Pt := ⟨base 0⟩\nprivate theorem hidden : True := trivial\nend Collatz\n",
    }
    X.stage(list(texts), texts, src)
    for m in texts:
        rc, out, _, _ = X.compile_module(m, src, bdir)
        assert rc == 0, out
    assert X.compile_module("Collatz.A", src, bdir)[1] == "up to date"
    g, _ = X.extract(list(texts), bdir)
    assert g["Collatz.useBase"]["uses"] == ["Collatz.base"]
    assert set(g["Collatz.mkPt"]["uses"]) == {
        "Collatz.Pt",
        "Collatz.Pt.mk",
        "Collatz.base",
    }
    assert (
        g["Collatz.useBase"]["module"] == "Collatz.B"
        and g["Collatz.useBase"]["mathlib"] > 0
    )
    assert "Collatz.hidden" in g


def test_select_exact() -> None:
    g = X.fold(X.parse_extract(OUT))
    assert X.select_exact(g, "B") == {"Collatz.S.mk", "Collatz.useS"}  # module stem
    assert X.select_exact(g, "useS,Collatz.bar") == {"Collatz.useS", "Collatz.bar"}
    with pytest.raises(SystemExit):
        X.select_exact(g, "nope")


# ---------------------------------------------------------------- reference lexer (the character loop blank_code replaced, 21 Dec)
def _blank_code_ref(text: str) -> str:
    """The text with comments (nested block, line, docstrings) and string/char literals replaced by spaces.
    Newlines are kept so positions stay meaningful."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        c = text[i]
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            out.append("".join("\n" if ch == "\n" else " " for ch in text[i:j]))
            i = j
        elif c == "'" and (
            i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'!?.")
        ):
            # a char literal 'x' or '\n' (a prime after an identifier, h', is not one)
            m = re.match(r"'(?:\\.[^']{0,8}|[^'\\\n])'", text[i:])
            if m:
                out.append(" " * len(m.group(0)))
                i += len(m.group(0))
            else:
                out.append(c)
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


@pytest.mark.parametrize("seed", range(6))
def test_blank_code_matches_reference(seed: int) -> None:
    """The regex-jumping lexer (fast enough for the ~1 GB snapshot) must blank exactly what the old loop did."""
    rnd = random.Random(seed)
    alphabet = [
        "/-",
        "-/",
        "--",
        '"',
        "'",
        "\\",
        "\n",
        "a",
        "h'",
        " ",
        "x",
        "'\\n'",
        "'a'",
        "-",
        "/",
        "_'",
        "#eval",
    ]
    for _ in range(400):
        t = "".join(rnd.choice(alphabet) for _ in range(rnd.randint(0, 40)))
        assert X.blank_code(t) == _blank_code_ref(t), repr(t)


def test_blank_code_reference_on_tricky_cases() -> None:
    for t in [
        '"a\\',
        "/- /- -/ x",
        "/-/ y -/ z",
        "'\\''",
        'x "\\"" #eval',
        "h' 'c' -- c\nd",
        "a/-b-/c",
    ]:
        assert X.blank_code(t) == _blank_code_ref(t), repr(t)


# ---------------------------------------------------------------- staleness (#470 part 1)
def _olean(build: Path, mod: str, ns: int) -> Path:
    o = build / X.module_path(mod).replace(".lean", ".olean")
    o.parent.mkdir(parents=True, exist_ok=True)
    o.write_text("o")
    os.utime(o, ns=(ns, ns))
    return o


def test_stale_hash_and_transitive_imports(tmp_path: Path) -> None:
    src, b = tmp_path / "src", tmp_path / "build"
    texts = {
        "Collatz.A": "def a := 1\n",
        "Collatz.B": "import Collatz.A\n",
        "Collatz.C": "import Collatz.B\n",
    }
    X.stage(list(texts), texts, src)
    for m in texts:
        os.utime(src / X.module_path(m), ns=(10**18, 10**18))
    assert X.stale("Collatz.A", src, b) == "no olean"
    for i, m in enumerate(texts):
        _olean(b, m, 2 * 10**18 + i)  # newer than sources, dependencies first
    # no recorded hash yet, olean newer than the source: current, and the hash is recorded now
    assert X.stale("Collatz.C", src, b, {"Collatz.A", "Collatz.B"}) is None
    assert (b / "Collatz/C.srchash").read_text().strip() == X.source_hash(
        texts["Collatz.C"]
    )
    # A's olean becomes newer than C's: C is stale through B (transitive), though its own source is unchanged
    _olean(b, "Collatz.A", 3 * 10**18)
    assert (
        X.stale("Collatz.C", src, b, {"Collatz.A", "Collatz.B"})
        == "import Collatz.A rebuilt"
    )
    assert (
        X.stale("Collatz.C", src, b, {"Collatz.B"}) is None
    )  # only direct imports: the old bug
    # the source text changes but its mtime is older than the olean (e.g. restored copy): the hash catches it
    (src / "Collatz/C.lean").write_text(
        "import Collatz.B\ntheorem t : True := trivial\n"
    )
    os.utime(src / "Collatz/C.lean", ns=(10**18, 10**18))
    assert X.stale("Collatz.C", src, b) == "source changed"


def test_compile_module_removes_old_olean_on_failure(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    src, b = tmp_path / "src", tmp_path / "build"
    X.stage(["Collatz.A"], {"Collatz.A": "x"}, src)
    _olean(b, "Collatz.A", 1)  # older than the source: stale
    monkeypatch.setattr(X, "run_lean_full", lambda *a, **k: (1, "error", 1, 10, 5))
    assert X.compile_module("Collatz.A", src, b)[0] == 1
    assert not (b / "Collatz/A.olean").exists()


# ---------------------------------------------------------------- parallel scheduling (--jobs)
def _fake_compile(
    log: list[tuple[str, str]], fail: frozenset[str] = frozenset(), delay: float = 0.05
) -> Any:
    lock = threading.Lock()
    live = {"n": 0, "max": 0}

    def fn(m: str) -> tuple[int, str, int, int, int]:
        with lock:
            log.append(("start", m))
            live["n"] += 1
            live["max"] = max(live["max"], live["n"])
        time.sleep(delay)
        with lock:
            live["n"] -= 1
            log.append(("end", m))
        return (1, "boom", 0, 0, 0) if m in fail else (0, "", 1, 100, 50)

    setattr(fn, "live", live)
    return fn


DIAMOND = {"A": [], "B": ["A"], "C": ["A"], "D": ["A"], "E": ["B", "C"], "F": ["D"]}


def test_compile_all_parallel_respects_imports() -> None:
    log: list[tuple[str, str]] = []
    fn = _fake_compile(log)
    order = ["A", "B", "C", "D", "E", "F"]
    compiled, failed, recs = X.compile_all(
        order, DIAMOND, fn, jobs=3, log=lambda s: None
    )
    assert sorted(compiled) == order and not failed
    pos = {(k, m): i for i, (k, m) in enumerate(log)}
    for m, ds in DIAMOND.items():
        for d in ds:
            assert pos[("end", d)] < pos[("start", m)]
    assert fn.live["max"] == 3  # B, C, D ran together
    assert recs["E"]["rebuilt"] and recs["E"]["footprint_mb"] == 50


def test_compile_all_failure_propagates_and_serial_default() -> None:
    log: list[tuple[str, str]] = []
    fn = _fake_compile(log, fail=frozenset({"B"}))
    compiled, failed, _ = X.compile_all(
        ["A", "B", "C", "D", "E", "F"], DIAMOND, fn, log=lambda s: None
    )
    assert fn.live["max"] == 1
    assert failed["B"] == "boom" and failed["E"] == "a dependency failed"
    assert sorted(compiled) == ["A", "C", "D", "F"]


def test_memory_check() -> None:
    vm = (
        "Mach Virtual Memory Statistics: (page size of 16384 bytes)\nPages free: 1000.\nPages active: 5.\n"
        "Pages inactive: 2000.\nPages speculative: 24.\nPages purgeable: 16.\n"
    )
    assert X.parse_vm_stat(vm) == (1000 + 2000 + 24 + 16) * 16384 // 1048576
    assert X.check_memory(3, 2000, 10000, 20) is None
    assert "exceeds --mem-gb" in (X.check_memory(3, 8000, 100000, 20) or "")
    assert "RAM free" in (X.check_memory(3, 4000, 10000, None) or "")
    assert (
        X.check_memory(3, 4000, -1, None) is None
    )  # unknown free RAM: only the budget applies


def test_mem_budget_counts_resident_size_like_jobs(tmp_path: Path) -> None:
    """Regression of 21 Dec: --jobs 3 with --mem-gb 20 passed the footprint check (3 x 3.9 GB) and then `./p jobs`
    killed the run at 20.8 GB summed RSS. The budget must be checked against resident size."""
    log = tmp_path / "usage.log"
    log.write_text(
        "t run A.lean rc=0 secs=9 peak_mb=8733 footprint_mb=3907 sandbox=1\n"
    )
    rss, foot = X.observed_rss_mb(log), X.observed_peak_mb(log)
    assert (rss, foot) == (8733, 3907)
    assert "summed RSS" in (X.check_memory(3, foot, 30000, 20, rss) or "")
    assert X.check_memory(2, foot, 30000, 20, rss) is None
    assert X.observed_rss_mb(tmp_path / "none.log") == 9000


def test_observed_peak_prefers_footprint(tmp_path: Path) -> None:
    log = tmp_path / "usage.log"
    log.write_text(
        "t run A.lean rc=0 secs=3 peak_mb=6000 sandbox=1\nt run pre.lean rc=0 secs=4 peak_mb=9000\n"
    )
    assert X.observed_peak_mb(log) == 6000  # resident size; non-sandboxed lines ignored
    log.write_text(
        log.read_text()
        + "t run B.lean rc=0 secs=3 peak_mb=6100 footprint_mb=900 sandbox=1\n"
    )
    assert X.observed_peak_mb(log) == 900
    assert X.observed_peak_mb(tmp_path / "none.log") == 6000


def test_build_refuses_jobs_beyond_memory(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(X, "available_mb", lambda: 8000)
    with pytest.raises(SystemExit, match="refusing to start"):
        X.build(["x"], jobs=3, peak_mb=6000)


# ---------------------------------------------------------------- cache merge (#470 part 2)
def test_merge_cache_replaces_only_rebuilt_modules() -> None:
    old = {
        "compiled": ["M.A", "M.B"],
        "failed": {"M.C": "err"},
        "skipped": {},
        "peak_mb": 5000,
        "targets": ["M.B"],
        "modules": {"M.A": {"source_hash": "h1"}, "M.B": {"source_hash": "h2"}},
        "nodes": {
            "a1": {"module": "M.A", "uses": []},
            "a2": {"module": "M.A", "uses": []},
            "b1": {"module": "M.B", "uses": ["a1"]},
        },
    }
    run = {
        "targets": ["M.C"],
        "compiled": ["M.A", "M.C"],
        "failed": {},
        "skipped": {"M.D": ["#eval"]},
        "extracted": ["M.A", "M.C"],
        "modules": {"M.A": {"source_hash": "h1b"}, "M.C": {"source_hash": "h3"}},
        "peak_mb": 6000,
        "built_at": "now",
        "snapshot": {"commit": "abc"},
        "jobs": 2,
        "wall_secs": 5,
    }
    graph = {
        "a1": {"module": "M.A", "uses": []},
        "c1": {"module": "M.C", "uses": ["a1"]},
    }
    r = X.merge_cache(old, run, graph)
    assert set(r["nodes"]) == {
        "a1",
        "b1",
        "c1",
    }  # a2 vanished with A's rebuild; B untouched
    assert (
        r["compiled"] == ["M.A", "M.B", "M.C"]
        and r["failed"] == {}
        and r["skipped"] == {"M.D": ["#eval"]}
    )
    assert (
        r["modules"]["M.A"]["source_hash"] == "h1b"
        and r["modules"]["M.B"]["source_hash"] == "h2"
    )
    assert (
        r["targets"] == ["M.B", "M.C"]
        and r["snapshot"] == {"commit": "abc"}
        and r["peak_mb"] == 6000
    )
    assert r["runs"][-1]["rebuilt"] == 2
    r2 = X.merge_cache(
        r,
        {
            **run,
            "compiled": [],
            "extracted": [],
            "modules": {},
            "failed": {"M.B": "broke"},
            "skipped": {},
        },
        {},
    )
    assert (
        "M.B" not in r2["compiled"]
        and "M.B" not in r2["modules"]
        and "b1" in r2["nodes"]
    )


# ---------------------------------------------------------------- snapshot source
def _snapshot(tmp: Path) -> Path:
    s = tmp / "snap"
    files = {
        "Collatz/Basic.lean": "import Mathlib\ndef base := 1\n",
        "Collatz/Community/A.lean": "import Collatz.Basic\ntheorem a : True := trivial\n",
        "Collatz/Community/B.lean": "import Collatz.Community.A\ntheorem b : True := trivial\n",
        "Collatz/Community/Bad.lean": "import Collatz.Basic\n#eval 1\n",
        "Collatz/Community/UsesBad.lean": "import Collatz.Community.Bad\n",
        "Collatz/Community/Odd-Name.lean": "theorem z : True := trivial\n",
        "Erdos1135/Basic.lean": "import FormalConjectures.Wikipedia.CollatzConjecture\n",
        "FormalConjectures/Wikipedia/CollatzConjecture.lean": "import Collatz.Basic\n",
        "Challenge.lean": "import Collatz.Basic\n",
        "lakefile.lean": "-- never run\n",
    }
    for p, t in files.items():
        (s / p).parent.mkdir(parents=True, exist_ok=True)
        (s / p).write_text(t)
    g = s / ".git"
    (g / "refs/heads").mkdir(parents=True)
    (g / "HEAD").write_text("ref: refs/heads/main\n")
    (g / "packed-refs").write_text("# pack-refs\n" + "a" * 40 + " refs/heads/main\n")
    return s


def test_snapshot_modules_reader_and_commit(tmp_path: Path) -> None:
    s = _snapshot(tmp_path)
    secret = tmp_path / "secret.lean"
    secret.write_text("theorem leaked : True := trivial\n")
    (s / "Collatz/Community/Link.lean").symlink_to(secret)
    (s / "Collatz/Linked").symlink_to(tmp_path, target_is_directory=True)
    mods = X.snapshot_modules(s)
    assert mods == [
        "Challenge",
        "Collatz.Basic",
        "Collatz.Community.A",
        "Collatz.Community.B",
        "Collatz.Community.Bad",
        "Collatz.Community.UsesBad",
        "Erdos1135.Basic",
        "FormalConjectures.Wikipedia.CollatzConjecture",
    ]
    rd = X.snapshot_reader(s)
    assert rd("Collatz.Community.Link") == (None, "symlink in the snapshot")
    assert rd("Collatz.Linked.secret") == (None, "symlink in the snapshot")
    assert rd("Collatz.Nope") == (None, "not in the snapshot")
    assert rd("Collatz.Basic")[0] == "import Mathlib\ndef base := 1\n"
    assert X.snapshot_commit(s) == "a" * 40
    (s / ".git/refs/heads/main").write_text("b" * 40 + "\n")
    assert X.snapshot_commit(s) == "b" * 40
    assert X.snapshot_commit(tmp_path) is None
    assert X.snapshot_module_of("B", mods) == "Collatz.Community.B"
    assert (
        X.snapshot_module_of("Collatz/Community/A.lean", mods) == "Collatz.Community.A"
    )
    with pytest.raises(SystemExit):
        X.snapshot_module_of("Basic", mods)  # Collatz.Basic and Erdos1135.Basic


def test_resolve_targets_all_and_sample(tmp_path: Path) -> None:
    s = _snapshot(tmp_path)
    mods, cl = X.resolve_targets([], s, True, None, 0)
    assert (
        "Collatz.Community.UsesBad" in cl["skipped"]
        and "Erdos1135.Basic" in cl["order"]
    )
    assert dict(X.skip_summary(cl["skipped"])) == {
        "#eval": 1,
        "imports a skipped file (only)": 1,
    }
    m1, c1 = X.resolve_targets([], s, False, 2, 7)
    m2, c2 = X.resolve_targets([], s, False, 2, 7)
    assert m1 == m2 and len(m1) == 2 and set(m1) <= set(cl["order"])
    for m in m1:  # each pick comes with its whole closure, dependencies first
        assert X.transitive(cl["deps"], m) <= set(c1["order"])
        assert all(
            c1["order"].index(d) < c1["order"].index(m)
            for d in X.transitive(cl["deps"], m)
        )
    with pytest.raises(SystemExit):
        X.resolve_targets([], None, True, None, 0)


def test_build_from_snapshot_merges(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Two builds into one cache, no real Lean: the second (after B's text changes) recompiles only B and keeps A's
    nodes; the snapshot commit and per-module source hashes are recorded."""
    s = _snapshot(tmp_path)
    proj = tmp_path / "proj"
    monkeypatch.setattr(X, "PROJECT", proj)
    monkeypatch.setattr(
        X, "ledger_dirs", lambda project=proj: (proj / "src", proj / "build")
    )
    monkeypatch.setattr(X, "cache_path", lambda: tmp_path / "cache" / "deps-exact.json")
    monkeypatch.setattr(X, "available_mb", lambda: 10**6)
    calls: list[str] = []

    def fake_run(
        args: list[str], build: Path, label: str, *a: Any, **k: Any
    ) -> tuple[int, str, int, int, int]:
        out = Path(args[args.index("-o") + 1])
        out.write_text("olean")
        calls.append(label)
        return 0, "", 1, 6000, 700

    def fake_extract(mods: list[str], bdir: Path) -> tuple[dict[str, Any], int]:
        return {
            f"{m}.d{len(calls)}": {
                "module": m,
                "kind": "theorem",
                "mathlib": 0,
                "uses": [],
            }
            for m in mods
        }, 1

    monkeypatch.setattr(X, "run_lean_full", fake_run)
    monkeypatch.setattr(X, "extract", fake_extract)
    r = X.build(["B"], snapshot=s, jobs=2, peak_mb=700)
    assert (
        calls == ["Basic.lean", "A.lean", "B.lean"]
        and r["snapshot"]["commit"] == "a" * 40
    )
    assert not (proj / "src/lakefile.lean").exists()  # only module texts are copied
    first = set(r["nodes"])
    assert r["modules"]["Collatz.Community.B"]["source_hash"] == X.source_hash(
        (s / "Collatz/Community/B.lean").read_text()
    )
    (s / "Collatz/Community/B.lean").write_text(
        "import Collatz.Community.A\ntheorem b2 : True := trivial\n"
    )
    r2 = X.build(["B"], snapshot=s, peak_mb=700)
    assert calls[3:] == ["B.lean"]
    assert (
        "Collatz.Community.B.d3" not in r2["nodes"]
        and "Collatz.Community.B.d4" in r2["nodes"]
    )
    assert {"Collatz.Basic.d3", "Collatz.Community.A.d3"} <= set(
        r2["nodes"]
    ) and first - set(r2["nodes"]) == {"Collatz.Community.B.d3"}
    assert len(r2["runs"]) == 2


@needs_sandbox
@pytest.mark.skipif(not X.lean_bin().exists(), reason="no local Lean toolchain")
def test_parallel_real_lean_tiny_project(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A tiny fixture project compiled for real with --jobs 2 under the sandbox; then a change to the base module
    rebuilds its users (staleness through imports), and nothing else."""
    monkeypatch.setattr(X, "USAGE_LOG", tmp_path / "usage.log")
    src, b = tmp_path / "src", tmp_path / "build"
    texts = {
        "Collatz.A": "namespace Collatz\ndef base (n : Nat) : Nat := n + 1\nend Collatz\n",
        "Collatz.B": "import Collatz.A\nnamespace Collatz\ntheorem tb : base 0 = 1 := rfl\nend Collatz\n",
        "Collatz.C": "import Collatz.A\nnamespace Collatz\ntheorem tc : base 1 = 2 := rfl\nend Collatz\n",
        "Collatz.D": "import Collatz.B\nnamespace Collatz\ntheorem td : base 2 = 3 := rfl\nend Collatz\n",
    }
    deps = {m: X._deps_of(t) for m, t in texts.items()}
    X.stage(list(texts), texts, src)

    def fn(m: str) -> tuple[int, str, int, int, int]:
        return X.compile_module_full(m, src, b, X.transitive(deps, m))

    compiled, failed, recs = X.compile_all(
        list(texts), deps, fn, jobs=2, log=lambda s: None
    )
    assert (
        not failed
        and sorted(compiled) == sorted(texts)
        and all(r["rebuilt"] for r in recs.values())
    )
    assert "footprint_mb=" in (tmp_path / "usage.log").read_text()
    texts["Collatz.A"] = texts["Collatz.A"].replace("n + 1", "1 + n")
    X.stage(["Collatz.A"], texts, src)
    compiled, failed, recs = X.compile_all(
        list(texts), deps, fn, jobs=2, log=lambda s: None
    )
    assert not failed, failed
    assert {m for m, r in recs.items() if r["rebuilt"]} == set(
        texts
    )  # A changed; B, C, D import it
    _, _, recs = X.compile_all(list(texts), deps, fn, jobs=2, log=lambda s: None)
    assert not any(r["rebuilt"] for r in recs.values())


# ---------------------------------------------------------------- 22 Dec: Omega import, false skips, timeout, --slow
def test_omega_import_is_allowed_and_nothing_broader() -> None:
    ok = "import Mathlib\nimport Lean.Elab.Tactic.Omega\ntheorem t : True := trivial\n"
    assert X.scan(ok) == []
    assert X.import_allowed("Lean.Elab.Tactic.Omega")
    for mod in ("Lean.Elab.Tactic.Simp", "Lean.Elab", "Lean.Elab.Tactic.Omega.Core"):
        assert not X.import_allowed(mod)
        assert f"import {mod}" in X.scan(f"import {mod}\n")
    assert "Lean.Elab." in X.scan(ok + "def f : Lean.Elab.Command.Foo := x\n")
    assert X.scan("import Mathlib Lean.Elab.Tactic.Omega\n")  # odd line: stays refused


@pytest.mark.parametrize(
    "text",
    [
        "theorem t (init : ℕ) : init = init := rfl",
        "theorem t : init n ≤ init (n + 1) := by\n    init n",
        "structure S where\n  init : ℕ\n  builtin_init : ℕ",
        "@[simp] theorem t (init : ℕ) : [init] = [init] := rfl",
        "theorem t : #s = 3 := h",
        "theorem t : #Sfin + #P.support + #S₀ + #univ = 3 := h",
    ],
)
def test_scan_22dec_false_skips(text: str) -> None:
    assert X.scan(text) == []


@pytest.mark.parametrize(
    "text,reason",
    [
        ("@[init] def f : ℕ := 1", "init"),
        ("@[simp, init g] def f : ℕ := 1", "init"),
        ("@[to_additive (attr := init)] def f : ℕ := 1", "init"),
        ("attribute [local init] f", "init"),
        ("attribute [simp]  f\nattribute\n  [builtin_init g] f", "builtin_init"),
        ("@[foo [x], init] def f : ℕ := 1", "init"),
        ("initialize x : ℕ ← pure 1", "initialize"),
        ("#eval 1", "#eval"),
        ("  #exit", "#exit"),
        ("/- c -/ #eval 1", "#eval"),
        ("#s", "#s"),
        ("def a := 1 #eval a", "#eval"),  # Lean takes commands mid-line too
        ("def a := 1 #exit", "#exit"),
        ("theorem t : True := by_elab foo", "by_elab"),
        ("simproc p (_ + 0) := fun e => foo e", "simproc"),
        ("dsimproc p (_ + 0) := foo", "dsimproc"),
        ("@[positivity x] def e : PositivityExt where eval := foo", "PositivityExt"),
        ('def a := s!"{by_elab foo}"', "interpolated string"),
        ('def a := s! /- c -/ "x {f "y"} z"', "interpolated string"),
        ('def a := r"\\"\n#eval a\ndef b := "x"', "raw string"),
        ('def a := r#"x"#', "raw string"),
    ],
)
def test_scan_22dec_refusals(text: str, reason: str) -> None:
    assert reason in X.scan(text)


def test_scan_allows_check_and_plain_brace_strings() -> None:
    assert X.scan("#check Nat\n") == []
    assert X.scan('def a : String := "{x}"\n') == []


def test_compile_all_timeout_skips_dependents_only() -> None:
    deps = {"a": [], "b": ["a"], "c": ["b"], "d": []}
    log: list[str] = []

    def fn(m: str) -> tuple[int, str, int, int, int]:
        return (X.TIMEOUT_RC, "", 7, 1, 1) if m == "a" else (0, "", 1, 1, 1)

    done, failed, _ = X.compile_all(["a", "b", "c", "d"], deps, fn, log=log.append)
    assert done == ["d"]
    assert failed == {"a": "timeout after 7s", "b": "dep timeout", "c": "dep timeout"}
    assert any("a timeout 7s" in ln for ln in log)


@pytest.mark.skipif(
    not Path("/usr/bin/time").exists() or os.uname().sysname != "Darwin",
    reason="macOS time -l",
)
def test_communicate_or_kill_kills_the_child_and_keeps_stats() -> None:
    p = subprocess.Popen(
        ["/usr/bin/time", "-l", "/bin/sleep", "30"],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    t0 = time.time()
    _, err, timed_out = X.communicate_or_kill(p, 0.5)
    assert timed_out and time.time() - t0 < 10
    assert "maximum resident set size" in err  # `time` survived its child and reported


def test_merge_cache_skipped_drops_old_failed() -> None:
    old = {"failed": {"a": "boom"}, "compiled": []}
    run = {
        "extracted": [],
        "compiled": [],
        "failed": {},
        "skipped": {"a": ["dep timeout"]},
        "modules": {},
        "targets": [],
        "peak_mb": 0,
        "built_at": "t",
    }
    r = X.merge_cache(old, run, {})
    assert r["failed"] == {} and r["skipped"] == {"a": ["dep timeout"]}


def test_slow_report(tmp_path: Path) -> None:
    text = (
        "set_option maxHeartbeats 0 in\n-- decide in a comment\n"
        "theorem t : True := by decide\n@[simp] theorem u : True := by native_decide\n"
    )
    (tmp_path / "Collatz").mkdir()
    (tmp_path / "Collatz" / "Big.lean").write_text(text)
    mods: dict[str, dict[str, Any]] = {
        f"Collatz.M{i}": {"secs": 1, "footprint_mb": 5} for i in range(10)
    }
    mods["Collatz.Big"] = {
        "secs": 90,
        "footprint_mb": 19000,
        "source_hash": X.source_hash(text),
    }
    mods["Collatz.Idle"] = {"secs": 0}
    out = X.slow_report(mods, [X.snapshot_reader(tmp_path)], top=1)
    row = out.splitlines()[1]
    assert "90" in row and "19000" in row and "Collatz.Big" in row
    assert row.endswith("; decide 1, native_decide 1, set_option maxHeartbeats 1")
    assert "top 10 of 11 timed modules: 99 of 100 compile-secs (99%)" in out
    assert len(out.splitlines()) == 3


@needs_sandbox
@pytest.mark.skipif(not X.lean_bin().exists(), reason="no local Lean toolchain")
def test_real_compile_timeout(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(X, "USAGE_LOG", tmp_path / "usage.log")
    src, build = tmp_path / "src", tmp_path / "build"
    (src / "Collatz").mkdir(parents=True)
    (src / "Collatz" / "Slow.lean").write_text(
        "import Mathlib\ntheorem t : True := trivial\n"
    )
    rc, _, _, _, _ = X.compile_module_full("Collatz.Slow", src, build, timeout=1)
    assert rc == X.TIMEOUT_RC
    assert not X._out(build, "Collatz.Slow", ".olean").exists()
    assert "timeout=1" in (tmp_path / "usage.log").read_text()


# ---------------------------------------------------------------- 22 Dec: one-file notation allowlist
NOTE_MOD = "Collatz.Community.Ledger.Noted"
NOTED = (
    'import Mathlib\nlocal notation "Meets" => Nat.succ\ntheorem t : True := trivial\n'
)


def _allow(monkeypatch: pytest.MonkeyPatch, text: str) -> None:
    monkeypatch.setattr(
        X, "NOTATION_ALLOWLIST", frozenset({(NOTE_MOD, X.source_hash(text))})
    )


def _closure_of(mod: str, text: str) -> dict[str, Any]:
    return X.closure([mod], [], read=lambda m: (text, ""))


def test_allowlist_passes_the_exact_bytes(monkeypatch: pytest.MonkeyPatch) -> None:
    _allow(monkeypatch, NOTED)
    cl = _closure_of(NOTE_MOD, NOTED)
    assert cl["order"] == [NOTE_MOD]
    assert X.allowlist_lines(cl) == [f"{NOTE_MOD}: {X.ALLOWLIST_NOTE}"]


@pytest.mark.parametrize(
    "mod,text,reason",
    [
        (NOTE_MOD, NOTED.replace("Meets", "Meetz"), "notation"),  # one byte changed
        ("Collatz.Community.Ledger.Other", NOTED, "notation"),  # same hash
    ],
)
def test_allowlist_is_pinned(
    monkeypatch: pytest.MonkeyPatch, mod: str, text: str, reason: str
) -> None:
    _allow(monkeypatch, NOTED)
    cl = _closure_of(mod, text)
    assert cl["skipped"][mod] == [reason]
    assert cl["allowlisted"] == []


def test_allowlist_drops_only_notation(monkeypatch: pytest.MonkeyPatch) -> None:
    text = NOTED + 'macro "foo" : term => `(0)\n'
    _allow(monkeypatch, text)
    cl = _closure_of(NOTE_MOD, text)
    assert cl["skipped"][NOTE_MOD] == ["macro"]
    assert cl["allowlisted"] == []


def test_allowlist_has_exactly_the_approved_files() -> None:
    # each entry was approved by the user one file at a time (22 Dec 2026); never extend without a new approval
    assert sorted(m for m, _ in X.NOTATION_ALLOWLIST) == [
        "Collatz.Community.Ledger.OriginalSparseComponentSeparation",
        "Collatz.Community.Ledger.OriginalSparseFirstFailure",
    ]


# ---------------------------------------------------------------- memory cap, incremental cache, --exclude
def _sleeper() -> subprocess.Popen[str]:
    """A wrapper with one child, like `/usr/bin/time` with lean."""
    return subprocess.Popen(
        ["/bin/sh", "-c", "sleep 30; :"],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )


def test_footprint_cap_kills_the_child_that_crosses_it() -> None:
    p = _sleeper()
    readings = iter([None, 100 * 1048576, 13 * 1024**3])
    cap = X.FootprintCap(p.pid, 12 * 1024, read=lambda pid: next(readings))
    t0 = time.time()
    _, _, killed = X.communicate_or_kill(p, 60, cap, poll=0.1)
    assert killed and time.time() - t0 < 15
    assert cap.reason() == "memory cap 12 GB (footprint 13.0 GB)"


def test_read_footprint_of_ourselves() -> None:
    used = X.read_footprint(os.getpid())
    assert used is not None and 1048576 < used < 64 * 1024**3


@pytest.mark.skipif(os.uname().sysname != "Darwin", reason="macOS time -l")
def test_run_lean_full_memory_cap(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """`sleep` stands in for lean."""
    monkeypatch.setattr(X, "lean_bin", lambda: Path("/bin/sleep"))
    monkeypatch.setattr(X, "USAGE_LOG", tmp_path / "usage.log")
    monkeypatch.setattr(X, "read_footprint", lambda pid: 3 * 1024**3)
    rc, out, _, _, _ = X.run_lean_full(
        ["30"], tmp_path / "b", "x", sandbox=False, cap_mb=2048
    )
    assert rc == X.MEMCAP_RC and out == "memory cap 2 GB (footprint 3.0 GB)"
    assert "memcap=1" in (tmp_path / "usage.log").read_text()
    assert not X.LIVE


def test_compile_all_memory_cap_skips_dependents_only() -> None:
    why = "memory cap 12 GB (footprint 27.0 GB)"
    deps = {"a": [], "b": ["a"], "c": []}
    seen: list[tuple[str, str]] = []

    def fn(m: str) -> tuple[int, str, int, int, int]:
        return (X.MEMCAP_RC, why, 7, 1, 1) if m == "a" else (0, "", 1, 1, 1)

    done, failed, _ = X.compile_all(
        ["a", "b", "c"],
        deps,
        fn,
        log=lambda s: None,
        on_done=lambda m, rec, w: seen.append((m, w)),
    )
    assert done == ["c"] and failed == {"a": why, "b": "a dependency failed"}
    assert ("a", why) in seen and ("c", "") in seen
    assert X.run_notes({"failed": failed, "skipped": {}}) == [f"  a: {why}"]
    report = X.slow_report({}, [], failed=failed)
    assert "killed by the memory cap (1)" in report and f"a: {why}" in report


def _fake_project(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, stop_at: str = ""
) -> tuple[Path, list[str]]:
    """A snapshot (Basic <- A <- B) built with a fake lean; compiling `stop_at` interrupts the build."""
    proj = tmp_path / "proj"
    monkeypatch.setattr(X, "ledger_dirs", lambda: (proj / "src", proj / "build"))
    monkeypatch.setattr(X, "cache_path", lambda: tmp_path / "cache" / "deps-exact.json")
    monkeypatch.setattr(X, "available_mb", lambda: 10**6)
    calls: list[str] = []

    def fake_run(
        args: list[str], build: Path, label: str, *a: Any, **k: Any
    ) -> tuple[int, str, int, int, int]:
        out = Path(args[args.index("-o") + 1])
        out.write_text("olean")
        if label == stop_at:
            raise KeyboardInterrupt
        calls.append(label)
        return 0, "", 9, 6000, 700

    def fake_extract(mods: list[str], bdir: Path) -> tuple[dict[str, Any], int]:
        node = {"kind": "theorem", "mathlib": 0, "uses": []}
        return {f"{m}.d": {"module": m, **node} for m in mods}, 1

    monkeypatch.setattr(X, "run_lean_full", fake_run)
    monkeypatch.setattr(X, "extract", fake_extract)
    return _snapshot(tmp_path), calls


def test_interrupted_build_keeps_finished_modules(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    s, calls = _fake_project(tmp_path, monkeypatch, stop_at="B.lean")
    with pytest.raises(KeyboardInterrupt):
        X.build(["B"], snapshot=s, peak_mb=700)
    mods = X.load_exact()["modules"]
    assert sorted(mods) == ["Collatz.Basic", "Collatz.Community.A"]
    assert mods["Collatz.Community.A"]["pending_extract"]
    # B's partial olean has no matching hash: it must not look current
    build = tmp_path / "proj" / "build"
    assert X.stale("Collatz.Community.B", tmp_path / "proj" / "src", build)
    s2 = tmp_path / "again"
    s2.mkdir()
    _, calls2 = _fake_project(s2, monkeypatch)
    monkeypatch.setattr(X, "ledger_dirs", lambda: (tmp_path / "proj" / "src", build))
    monkeypatch.setattr(X, "cache_path", lambda: tmp_path / "cache" / "deps-exact.json")
    r = X.build(["B"], snapshot=s, peak_mb=700)
    assert calls2 == ["B.lean"]  # A and Basic are fresh
    assert "Collatz.Community.A.d" in r["nodes"]  # and get extracted now
    assert r["modules"]["Collatz.Community.A"]["secs"] == 9
    assert "pending_extract" not in r["modules"]["Collatz.Community.A"]


def test_sigterm_flushes_checkpoint(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    s, _ = _fake_project(tmp_path, monkeypatch)
    fake = X.run_lean_full

    def term_at_b(
        args: list[str], build: Path, label: str, *a: Any, **k: Any
    ) -> tuple[int, str, int, int, int]:
        if label == "B.lean":
            os.kill(os.getpid(), signal.SIGTERM)
            time.sleep(0.5)
        return fake(args, build, label, *a, **k)

    monkeypatch.setattr(X, "run_lean_full", term_at_b)
    before = signal.getsignal(signal.SIGTERM)
    with pytest.raises(SystemExit) as e:
        X.build(["B"], snapshot=s, peak_mb=700)
    assert e.value.code == 128 + signal.SIGTERM
    assert "Collatz.Community.A" in X.load_exact()["modules"]
    assert signal.getsignal(signal.SIGTERM) == before


def test_exclude_skips_module_and_users(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    s, calls = _fake_project(tmp_path, monkeypatch)
    r = X.build(["B"], snapshot=s, peak_mb=700, exclude=["*.Community.A"])
    assert calls == ["Basic.lean"]
    assert r["skipped"]["Collatz.Community.A"] == ["excluded"]
    assert r["skipped"]["Collatz.Community.B"] == [
        "imports skipped Collatz.Community.A"
    ]
    assert X.run_notes(r["run"]) == ["  excluded (1): Collatz.Community.A"]


def test_past_monster_does_not_block_jobs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    s, calls = _fake_project(tmp_path, monkeypatch)
    monkeypatch.setattr(X, "observed_peak_mb", lambda: 27000)
    monkeypatch.setattr(X, "available_mb", lambda: 26000)
    X.build(["B"], snapshot=s, jobs=2)  # 2 x 12 GB cap fits, 2 x 27 GB would not
    assert len(calls) == 3


@pytest.mark.skipif(os.uname().sysname != "Darwin", reason="macOS time -l")
@pytest.mark.parametrize(
    "text",
    [
        "error: (kernel) excessive memory consumption detected",
        "excessive memory consumption detected at 'x' (potential solution: ..)",
        "INTERNAL PANIC: out of memory",
    ],
)
def test_run_lean_full_reads_lean_memory_abort(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, text: str
) -> None:
    """A shell stands in for a lean that aborts under --memory."""
    monkeypatch.setattr(X, "lean_bin", lambda: Path("/bin/sh"))
    monkeypatch.setattr(X, "USAGE_LOG", tmp_path / "usage.log")
    args = ["-c", 'echo "$0" >&2; exit 1', text]
    rc, out, _, _, _ = X.run_lean_full(
        args, tmp_path / "b", "x", sandbox=False, cap_mb=12288
    )
    assert rc == X.MEMCAP_RC and out.startswith("memory cap 12 GB (")
    assert out.endswith("lean --memory abort)")
    rc, out, _, _, _ = X.run_lean_full(args, tmp_path / "b", "x", sandbox=False)
    assert rc == 1 and text in out  # no cap asked for: an ordinary failure


@pytest.mark.parametrize("cap_mb, flag", [(12288, ["--memory=18432"]), (0, [])])
def test_compile_passes_lean_memory_limit(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, cap_mb: int, flag: list[str]
) -> None:
    """--memory is the cap plus the shared-olean allowance: lean counts resident size."""
    seen: list[str] = []

    def fake_run(
        args: list[str], build: Path, label: str, *a: Any, **k: Any
    ) -> tuple[int, str, int, int, int]:
        seen.extend(args)
        return 0, "", 1, 1, 1

    monkeypatch.setattr(X, "run_lean_full", fake_run)
    (tmp_path / "src").mkdir()
    (tmp_path / "src" / "A.lean").write_text("theorem a : True := trivial\n")
    X.compile_module_full("A", tmp_path / "src", tmp_path / "b", cap_mb=cap_mb)
    assert [x for x in seen if x.startswith("--memory")] == flag


# ---------------------------------------------------------------- --stub
PIECE = """import Collatz.Basic
/-! a piece: theorem in a comment := by -/
namespace N
def idx : List ℕ := [1, 2]
/-- doc -/
theorem walk : idx.length = 2 := by
  -- theorem := in a comment
  decide +kernel

/-- next doc -/
@[simp] lemma two {P : ℕ → Prop} (h : ∀ n, P n := by intro; simp) :
    let k := 2; P k :=
  h _
theorem eqns : ∀ n : ℕ, 0 ≤ n
  | 0 => le_rfl
  | n+1 => Nat.zero_le _
theorem abs (x : ℤ) :
    |x| ≤ |x| := le_rfl
theorem wh : Inhabited ℕ where
  default := 0
open Nat in
example : "a" = "a" := rfl
#print axioms walk
end N
"""

STUBBED = """import Collatz.Basic
/-! a piece: theorem in a comment := by -/
namespace N
def idx : List ℕ := [1, 2]
/-- doc -/
theorem walk : idx.length = 2 := sorry

/-- next doc -/
@[simp] lemma two {P : ℕ → Prop} (h : ∀ n, P n := by intro; simp) :
    let k := 2; P k := sorry
theorem eqns : ∀ n : ℕ, 0 ≤ n
  := sorry
theorem abs (x : ℤ) :
    |x| ≤ |x| := sorry
theorem wh : Inhabited ℕ := sorry
open Nat in
example : "a" = "a" := sorry
#print axioms walk
end N
"""


def test_stub_text_replaces_proofs_only() -> None:
    assert X.stub_text(PIECE) == (STUBBED, 6)
    assert X.stub_text("def a : ℕ := 1\n") == ("def a : ℕ := 1\n", 0)


@pytest.mark.parametrize(
    "text, line",
    [
        ("theorem t : True := by\nintro x\nsimp\n", 2),  # tactics at column 0
        ("theorem t : True\n", 1),  # no proof
        ("theorem a : True := trivial\n  def b := 1\n", 2),  # indented next command
        ("mutual\ntheorem a : True := trivial\nend\n", 1),
        ("theorem a : True := trivial theorem b : True := trivial\n", 1),
        ("theorem a : ∀ n : ℕ, match n with\n  | 0 => True\n  | _ => True\n", 1),
        ("theorem a : True := trivial\nfoo_command x\n", 2),
    ],
)
def test_stub_text_refuses_unknown_shapes(text: str, line: int) -> None:
    with pytest.raises(X.StubError, match=f"unrecognised shape at line {line}$"):
        X.stub_text(text)


def test_stub_marks_propagate() -> None:
    deps = {"a": [], "b": ["a"], "c": ["b"], "d": []}
    marks = X.stub_marks(["a", "b", "c", "d"], deps, {"a": 3})
    assert marks == {
        "a": {"stubbed": True, "stubbed_proofs": 3},
        "b": {"depends_on_stub": True},
        "c": {"depends_on_stub": True},
        "d": {},
    }


def test_build_with_stub(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    s, calls = _fake_project(tmp_path, monkeypatch)
    a = s / "Collatz" / "Community" / "A.lean"
    original = "import Collatz.Basic\ndef d : ℕ := 1\ntheorem a : d = 1 := by decide\n"
    a.write_text(original)
    r = X.build(["B"], snapshot=s, peak_mb=700, stub=["*.Community.A"])
    staged = tmp_path / "proj" / "src" / "Collatz" / "Community" / "A.lean"
    assert staged.read_text() == original.replace("by decide", "sorry")
    assert a.read_text() == original  # the snapshot is never written
    mods, nodes = r["modules"], r["nodes"]
    assert mods["Collatz.Community.A"]["stubbed_proofs"] == 1
    assert mods["Collatz.Community.B"]["depends_on_stub"]
    assert "depends_on_stub" not in mods["Collatz.Basic"]
    assert nodes["Collatz.Community.A.d"]["proof_stubbed"]
    assert nodes["Collatz.Community.B.d"]["depends_on_stub"]
    assert any("STUBBED: 1 proofs" in ln for ln in X.run_notes(r["run"]))
    assert "[STUBBED 1 proofs]" in X.slow_report(mods, [])
    # without --stub the real proof is compiled again and the marks go
    r2 = X.build(["B"], snapshot=s, peak_mb=700)
    assert calls[3:] == ["A.lean", "B.lean"]
    assert "stubbed" not in r2["modules"]["Collatz.Community.A"]
    assert "depends_on_stub" not in r2["nodes"]["Collatz.Community.B.d"]


def test_build_refuses_to_stub_unknown_shape(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    s, calls = _fake_project(tmp_path, monkeypatch)
    (s / "Collatz" / "Community" / "A.lean").write_text(
        "import Collatz.Basic\ntheorem a : True\n"
    )
    r = X.build(["B"], snapshot=s, peak_mb=700, stub=["*.A"])
    assert calls == ["Basic.lean"]
    assert r["skipped"]["Collatz.Community.A"] == ["stub: unrecognised shape at line 2"]
    assert "Collatz.Community.B" in r["skipped"]


def _index_entry(mod: str, text: str) -> dict[str, Any]:
    """A live index entry whose cached copy already exists, so no fetch happens."""
    f = {"path": X.module_path(mod), "sha": X.source_hash(text)}
    lp = L.local_path(f)
    lp.parent.mkdir(parents=True, exist_ok=True)
    lp.write_text(text)
    return f


def test_snapshot_reads_newer_modules_from_the_live_ledger(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """#529: TaoFourierDecay landed after the clone's last push and could not be built."""
    monkeypatch.setattr(L, "cache_dir", lambda: tmp_path / "cache")
    s = _snapshot(tmp_path)
    new = "Collatz.Community.Ledger.TaoFourierDecay"
    files = [
        _index_entry(new, "import Collatz.Community.A\nimport Collatz.Basic\n"),
        _index_entry("Collatz.Basic", "import Mathlib\ndef base := 2\n"),  # newer
        _index_entry(
            "Collatz.Community.A", (s / "Collatz/Community/A.lean").read_text()
        ),
    ]
    monkeypatch.setattr(X, "live_files", lambda: files)
    mods, cl = X.resolve_targets(["TaoFourierDecay"], s, False, None, 0)
    assert mods == [new] and not cl["skipped"]
    assert cl["order"] == ["Collatz.Basic", "Collatz.Community.A", new]
    assert cl["live"] == {new, "Collatz.Basic"}
    assert cl["texts"]["Collatz.Basic"].endswith("base := 2\n")
    assert "2 modules read from the live ledger" in capsys.readouterr().out
    # --all stays the snapshot's own set, and says what it leaves out
    _, every = X.resolve_targets([], s, True, None, 0)
    assert new not in every["order"] and every["live"] == set()
    assert "lacks 1 live ledger modules" in capsys.readouterr().out


def test_live_overlay_keeps_refusals_and_scans(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(L, "cache_dir", lambda: tmp_path / "cache")
    s = _snapshot(tmp_path)
    (s / "Collatz/Community/Link.lean").symlink_to(s / "Collatz/Basic.lean")
    files = [
        _index_entry("Collatz.Community.Link", "def l := 1\n"),
        _index_entry("Collatz.Community.Evil", "#eval 1\n"),
    ]
    used: set[str] = set()
    rd = X.overlay_reader(X.snapshot_reader(s), files, False, used)
    assert rd("Collatz.Community.Link") == (None, "symlink in the snapshot")
    assert rd("Collatz.Nope")[1] == "not in the snapshot; not in the ledger index"
    cl = X.closure(["Collatz.Community.Evil"], [], read=rd)
    assert "#eval" in cl["skipped"]["Collatz.Community.Evil"]
    assert used == {"Collatz.Community.Evil"}


def test_linux_refuses_cleanly_without_sandbox_exec(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """No sandbox-exec (Linux): a clear refusal up front, and sandboxed() never falls through to a bare command."""
    monkeypatch.setattr(X.sys, "platform", "linux")
    assert not X.sandbox_exec_available()
    with pytest.raises(SystemExit, match="needs macOS /usr/bin/sandbox-exec"):
        X.require_sandbox("build")
    with pytest.raises(X.SandboxUnavailable):
        X.sandboxed(["/bin/true"], tmp_path)
    with pytest.raises(SystemExit, match="lean exact check: needs macOS"):
        X.cmd_exact(argparse.Namespace(from_snapshot=None, slow=False, action="check", targets=["x.lean"]))
