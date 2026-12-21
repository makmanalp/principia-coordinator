"""lean exact: safety scanner, import closure, sandbox profile, folding and the exact-vs-text comparison."""

from __future__ import annotations

import http.server
import threading
from pathlib import Path
from typing import Any

import pytest

from principia import leanexact as X, leanfiles as L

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
        ("import Erdos1135.ND.Foo", "import Erdos1135.ND.Foo"),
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
    assert "(deny network*)" in p and "(deny file-write*)" in p
    allows = [ln for ln in p.splitlines() if ln.startswith("(allow file-write")]
    assert len(allows) == 2 and '"/dev/null"' in allows[1]
    assert str(Path(str(tmp_path)).resolve() / "b") in allows[0]


def test_profile_quotes_paths() -> None:
    assert '\\"' in X.sandbox_profile(Path('/tmp/we"ird'))


needs_sandbox = pytest.mark.skipif(
    not Path("/usr/bin/sandbox-exec").exists(), reason="macOS sandbox-exec only"
)


def _serve() -> tuple[http.server.HTTPServer, str]:
    class Quiet(http.server.SimpleHTTPRequestHandler):
        def log_message(self, format: str, *args: Any) -> None:
            pass

    srv = http.server.HTTPServer(("127.0.0.1", 0), Quiet)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return srv, f"http://127.0.0.1:{srv.server_port}/"


@needs_sandbox
def test_sandbox_blocks_shell_write_and_network(tmp_path: Path) -> None:
    import subprocess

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
    finally:
        srv.shutdown()
        srv.server_close()
    assert ok.returncode == 0 and (b / "in").exists()
    assert bad.returncode != 0 and not (tmp_path / "out").exists()
    assert net.returncode != 0
    assert ctl.returncode == 0  # the server was reachable without the sandbox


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
    assert c["write_outside"] == "ok" and c["net"].endswith(
        "code=200"
    )  # control: the probe itself works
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
