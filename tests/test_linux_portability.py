"""Linux portability (Coda's run on Linux x86_64, 31 Dec): PDF extraction chain and `lib add` metadata."""

from __future__ import annotations

import json
import subprocess
from collections.abc import Callable
from pathlib import Path

import pytest

from principia import libadd, pdftext


def _which(*have: str) -> Callable[[str], str | None]:
    return lambda name: f"/usr/bin/{name}" if name in have else None


def test_extractor_order_by_platform(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(pdftext, "_have_pypdf", lambda: True)
    monkeypatch.setattr(pdftext.shutil, "which", _which("osascript", "pdftotext"))
    monkeypatch.setattr(pdftext.sys, "platform", "darwin")
    assert pdftext.available() == ["osascript", "pdftotext", "pypdf"]
    monkeypatch.setattr(pdftext.sys, "platform", "linux")
    assert pdftext.available() == ["pdftotext", "pypdf"]
    monkeypatch.setattr(pdftext.shutil, "which", _which())
    assert pdftext.available() == ["pypdf"]
    monkeypatch.setattr(pdftext, "_have_pypdf", lambda: False)
    with pytest.raises(pdftext.NoExtractor, match="install poppler-utils"):
        pdftext.extract("a.pdf", "b.txt")


def test_falls_back_when_one_fails(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(pdftext, "available", lambda: ["osascript", "pdftotext"])

    def broken(pdf: str, out: str) -> None:
        raise FileNotFoundError("osascript")

    def works(pdf: str, out: str) -> None:
        Path(out).write_text("text layer")

    monkeypatch.setitem(pdftext.RUNNERS, "osascript", broken)
    monkeypatch.setitem(pdftext.RUNNERS, "pdftotext", works)
    out = tmp_path / "t.txt"
    assert pdftext.extract("a.pdf", str(out)) == "pdftotext"
    monkeypatch.setitem(
        pdftext.RUNNERS, "pdftotext", lambda pdf, out: None
    )  # rc 0 but no file
    out.unlink()
    with pytest.raises(
        pdftext.ExtractFailed, match="osascript: osascript; pdftotext: wrote no output"
    ):
        pdftext.extract("a.pdf", str(out))


def test_nonzero_exit_is_a_failure(monkeypatch: pytest.MonkeyPatch) -> None:
    """The old libadd ran osascript with no check: a failing extractor left text.txt silently empty."""
    monkeypatch.setattr(
        pdftext.subprocess,
        "run",
        lambda *a, **k: subprocess.CompletedProcess(a[0], 1, "", "boom"),
    )
    with pytest.raises(pdftext.ExtractFailed, match="exit 1: boom"):
        pdftext._pdftotext("a.pdf", "b.txt")


def _lib(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> tuple[Path, Path]:
    lib = tmp_path / "library"
    monkeypatch.setattr(libadd, "LIB", str(lib))
    pdf = tmp_path / "in.pdf"
    pdf.write_bytes(b"%PDF-1.4 fake")
    return lib, pdf


def test_lib_add_records_extractor(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    lib, pdf = _lib(monkeypatch, tmp_path)

    def fake(src: str, out: str) -> str:
        Path(out).write_text("x" * 500)
        return "pdftotext"

    monkeypatch.setattr(pdftext, "extract", fake)
    libadd.main(["k1", str(pdf), "Someone (2020), A paper"])
    meta = json.loads((lib / "k1" / "text.meta.json").read_text())
    assert meta["extractor"] == "pdftotext" and meta["bytes"] == 500
    assert (
        "| k1 | Someone (2020), A paper | yes (pdftotext) | stub |"
        in (lib / "INDEX.md").read_text()
    )


def test_lib_add_fails_loudly_without_extractor(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    lib, pdf = _lib(monkeypatch, tmp_path)
    monkeypatch.setattr(pdftext, "available", lambda: [])
    with pytest.raises(SystemExit, match="no PDF text extractor"):
        libadd.main(["k2", str(pdf)])
    assert (lib / "k2" / "paper.pdf").exists() and not (lib / "INDEX.md").exists()


def test_lib_ocr_says_macos_only(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    (tmp_path / "k").mkdir()
    (tmp_path / "k" / "paper.pdf").write_bytes(b"%PDF")
    monkeypatch.setattr(libadd, "LIB", str(tmp_path))
    monkeypatch.setattr(libadd.sys, "platform", "linux")
    with pytest.raises(SystemExit, match="macOS only"):
        libadd.ocr("k")


def test_proc_cwd_prefers_proc(monkeypatch: pytest.MonkeyPatch) -> None:
    from principia import stale

    monkeypatch.setattr(
        stale.os, "readlink", lambda p: "/home/x/repo" if p == "/proc/7/cwd" else ""
    )
    monkeypatch.setattr(
        stale.subprocess, "run", lambda *a, **k: pytest.fail("lsof called")
    )
    assert stale.proc_cwd(7) == "/home/x/repo"
