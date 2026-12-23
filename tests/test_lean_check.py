"""lean exact check: the sandbox command it builds, and missing/stubbed imports on a tiny fake build tree. No Lean."""

from __future__ import annotations

import subprocess
from pathlib import Path
from typing import Any

import pytest

from principia import leancheck as C
from principia import leanexact as X

LEDGER = "Collatz.Community.Ledger"


def test_check_command_denies_build_writes_and_network(tmp_path: Path) -> None:
    build, work = tmp_path / "ledger" / "build", tmp_path / "work"
    build.mkdir(parents=True)
    work.mkdir()
    cmd, env = X.lean_command(["f.lean"], build, work)
    assert cmd[0] == "/usr/bin/sandbox-exec"
    profile = cmd[2]
    assert "(deny default)" in profile and "(deny network*)" in profile
    assert "(allow network" not in profile
    writes = [x for x in profile.splitlines() if x.startswith("(allow file-write")]
    assert writes == [
        f'(allow file-write* (subpath "{work.resolve()}"))',
        '(allow file-write-data (literal "/dev/null"))',
    ]
    assert str(build.resolve()) in profile  # readable
    assert env["LEAN_PATH"].split(":")[0] == str(build)
    assert env["HOME"] == env["TMPDIR"] == str(work)


def _module(tmp: Path, name: str, text: str, olean: bool = True) -> None:
    src, build = X.ledger_dirs(tmp)
    rel = X.module_path(name)
    for p in (src / rel, build / rel):
        p.parent.mkdir(parents=True, exist_ok=True)
    (src / rel).write_text(text)
    if olean:
        (build / rel.replace(".lean", ".olean")).write_bytes(b"")
        (build / rel.replace(".lean", ".srchash")).write_text(X.source_hash(text))


def _tree(tmp: Path) -> dict[str, Any]:
    proof = "theorem a : True := trivial\n"
    _module(tmp, f"{LEDGER}.Stub", "theorem s : True := sorry\n")
    _module(tmp, f"{LEDGER}.Mid", f"import {LEDGER}.Stub\n{proof}")
    _module(tmp, f"{LEDGER}.Sorry", "theorem q : True := by sorry\n")
    _module(tmp, f"{LEDGER}.Gone", proof, olean=False)
    _module(tmp, f"{LEDGER}.Clean", "-- sorry in a comment\n" + proof)
    return {
        "modules": {
            f"{LEDGER}.Stub": {"stubbed": True},
            f"{LEDGER}.Mid": {"depends_on_stub": True},
        },
        "skipped": {f"{LEDGER}.Gone": ["excluded"]},
    }


def test_missing_and_stub_detection(tmp_path: Path) -> None:
    cache = _tree(tmp_path)
    text = "".join(
        f"import {LEDGER}.{n}\n" for n in ("Mid", "Sorry", "Gone", "Clean", "Nope")
    )
    src, build = X.ledger_dirs(tmp_path)
    got = C.check_imports("import Mathlib\n" + text, src, build, cache)
    assert got.total == 6  # Mid pulls in Stub
    assert got.stubbed == [f"{LEDGER}.Stub"]
    assert got.sorries == [f"{LEDGER}.Sorry"]
    assert sorted(got.missing) == [f"{LEDGER}.Gone", f"{LEDGER}.Nope"]
    assert "excluded" in got.missing[f"{LEDGER}.Gone"]
    assert "not staged" in got.missing[f"{LEDGER}.Nope"]


def test_stale_olean_and_unrecorded_stub(tmp_path: Path) -> None:
    cache = _tree(tmp_path)
    del cache["modules"][f"{LEDGER}.Stub"]  # no record: the source and Mid still tell
    src, build = X.ledger_dirs(tmp_path)
    (src / X.module_path(f"{LEDGER}.Mid")).write_text(
        f"import {LEDGER}.Stub\ntheorem b : True := trivial\n"
    )
    got = C.check_imports(f"import {LEDGER}.Mid\n", src, build, cache)
    assert got.sorries == [f"{LEDGER}.Stub"] and got.stubbed == [f"{LEDGER}.Mid"]
    assert got.stale == [f"{LEDGER}.Mid"]


def test_verdict_is_never_clean_on_stub_or_sorry() -> None:
    clean = C.Imports()
    stub = C.Imports(stubbed=[f"{LEDGER}.Stub"])
    assert C.verdict(0, clean, False) == "PASS"
    assert C.verdict(0, stub, False) == "PASS (depends on local stubs: Stub)"
    assert C.verdict(0, clean, True) == "PASS (this file uses sorry/axiom)"
    assert C.verdict(1, stub, False) == "FAIL"
    assert C.verdict(X.TIMEOUT_RC, clean, False) == "TIMEOUT"
    assert C.verdict(X.MEMCAP_RC, clean, False) == "MEMCAP"


def test_own_file_warnings() -> None:
    text = "import Mathlib\n-- sorry\naxiom bad : False\ntheorem t : True := by sorry\n"
    assert C.unproved_uses(text) == [(3, "axiom"), (4, "sorry")]
    assert any("warning: line 3: axiom" in x for x in C.report_lines(text, C.Imports()))


def test_trim() -> None:
    assert C.trim("a\nb\nc", 2) == "a\nb\n... (1 more lines)"


@pytest.mark.parametrize("missing", [True, False])
def test_check_runs_only_with_all_imports(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    missing: bool,
) -> None:
    cache = _tree(tmp_path)
    monkeypatch.setattr(X, "read_cache", lambda: cache)
    monkeypatch.setattr(X, "lean_bin", lambda: tmp_path / "lean")
    (tmp_path / "lean").write_text("")
    calls: list[Path] = []

    def fake(
        args: list[str], build: Path, label: str, **kw: Any
    ) -> tuple[int, str, int, int, int]:
        work = kw["work"]
        calls.append(work)
        assert work != build and build not in work.parents
        assert (work / "mine.lean").is_file()
        return 0, f"{work}/mine.lean:1:0: note", 3, 100, 50

    monkeypatch.setattr(X, "run_lean_full", fake)
    f = tmp_path / "mine.lean"
    f.write_text(f"import {LEDGER}.{'Gone' if missing else 'Mid'}\n")
    rc = C.check(f, project=tmp_path)
    out = capsys.readouterr().out
    if missing:
        assert rc == 1 and not calls and "MISSING" in out
    else:
        assert rc == 0 and "PASS (depends on local stubs: Stub) 3s" in out
        assert f"{f}:1:0: note" in out and not calls[0].exists()


@pytest.mark.skipif(
    not Path("/usr/bin/sandbox-exec").exists(), reason="macOS sandbox-exec only"
)
def test_build_dir_really_read_only(tmp_path: Path) -> None:
    build, work = tmp_path / "build", tmp_path / "work"
    build.mkdir()
    work.mkdir()
    (build / "a.olean").write_text("x")
    for target, ok in ((work / "new", True), (build / "new", False)):
        r = subprocess.run(
            X.sandboxed(["/usr/bin/touch", str(target)], work, [build]),
            capture_output=True,
        )
        assert (r.returncode == 0) is ok and target.exists() is ok
    r = subprocess.run(
        X.sandboxed(["/bin/cat", str(build / "a.olean")], work, [build]),
        capture_output=True,
    )
    assert r.stdout == b"x"
