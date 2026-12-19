"""Windows portability: no POSIX-only imports at module load, LF-only canonical outputs, UTF-8 streams."""
import importlib
import io
import os  # noqa: F401
import sys

from principia import cli, guard


def test_guard_imports_without_resource(monkeypatch):
    monkeypatch.setitem(sys.modules, "resource", None)
    try:
        g = importlib.reload(guard)
        assert g.resource is None
        assert g.limit_memory(100) is False
        assert g.rss_mb() == 0.0
    finally:
        monkeypatch.undo()
        importlib.reload(guard)


def test_utf8_streams_cp1252(monkeypatch):
    raw = io.BytesIO()
    out = io.TextIOWrapper(raw, encoding="cp1252", errors="strict")
    monkeypatch.setattr(sys, "stdout", out)
    monkeypatch.setattr(sys, "stderr", io.TextIOWrapper(io.BytesIO(), encoding="cp1252"))
    cli.utf8_streams()
    print("coalescence ★")
    out.flush()
    assert "★".encode("utf-8") in raw.getvalue()


def test_affine_outputs_lf_only(tmp_path, monkeypatch):
    from principia.affine import mapforest
    real_open = open

    def crlf_open(file, mode="r", *a, **k):  # a Windows-like text layer: newline=None translates \n to \r\n
        if "w" in mode and "b" not in mode and k.get("newline", None) is None:
            k["newline"] = "\r\n"
        return real_open(file, mode, *a, **k)
    monkeypatch.setattr("builtins.open", crlf_open)
    cfg = {"name": "t", "map": {"preset": "collatz"}, "grammar": {"name": "desc", "levels": 4}}
    mapforest.run(cfg, str(tmp_path), log=lambda *_: None)
    monkeypatch.undo()
    for f in tmp_path.iterdir():
        assert b"\r\n" not in f.read_bytes(), f.name
