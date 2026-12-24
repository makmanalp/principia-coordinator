"""./p lib render: page-spec parsing, caps, backend detection, and a real render of a tiny PDF (skipped without a backend)."""
import os, subprocess, sys  # noqa: F401
import pytest
from principia import librender as R


def tiny_pdf(path, pages=2):
    objs = ["<</Type/Catalog/Pages 2 0 R>>",
            "<</Type/Pages/Kids[%s]/Count %d>>" % (" ".join(f"{3 + 2*i} 0 R" for i in range(pages)), pages)]
    for i in range(pages):
        objs.append(f"<</Type/Page/Parent 2 0 R/MediaBox[0 0 200 100]/Contents {4 + 2*i} 0 R>>")
        s = "0 0 0 rg 20 20 100 40 re f"
        objs.append(f"<</Length {len(s)}>>stream\n{s}\nendstream")
    out = b"%PDF-1.4\n"; offs = []
    for n, o in enumerate(objs, 1):
        offs.append(len(out)); out += f"{n} 0 obj\n{o}\nendobj\n".encode()
    x = len(out)
    out += f"xref\n0 {len(objs)+1}\n0000000000 65535 f \n".encode()
    for o in offs: out += f"{o:010d} 00000 n \n".encode()
    out += f"trailer<</Size {len(objs)+1}/Root 1 0 R>>\nstartxref\n{x}\n%%EOF\n".encode()
    with open(path, "wb") as f:
        f.write(out)


def test_parse_pages():
    assert R.parse_pages("3,5-7,3") == [3, 5, 6, 7]
    assert R.parse_pages("1") == [1]


@pytest.mark.parametrize("bad", ["", "0", "a", "5-3", "1-21", "1-10,11-21", "-2", "1;2"])
def test_parse_pages_rejects(bad):
    with pytest.raises(ValueError):
        R.parse_pages(bad)


def test_clamp_dpi():
    assert R.clamp_dpi(5000) == 300 and R.clamp_dpi(1) == 36 and R.clamp_dpi(150) == 150


def test_detect_backend():
    have = lambda *names: (lambda n: "/x/" + n if n in names else None)
    assert R.detect_backend(have("swiftc", "sips"), "darwin") == "swift"
    assert R.detect_backend(have("sips"), "darwin") == "sips"
    assert R.detect_backend(have(), "darwin") is None
    assert R.detect_backend(have("swiftc"), "linux") is None


def test_no_backend_message(tmp_path, monkeypatch):
    monkeypatch.setattr(R, "detect_backend", lambda *a, **k: None)
    with pytest.raises(SystemExit) as e:
        R.render(str(tmp_path / "a.pdf"), [1], 150, str(tmp_path / "o"))
    assert "no renderer found" in str(e.value)


def test_out_next_to_pdf_refused(tmp_path):
    pdf = tmp_path / "a.pdf"; tiny_pdf(pdf)
    with pytest.raises(SystemExit) as e:
        R.main([str(pdf), "--out", str(tmp_path / "sub")])
    assert "next to the PDF" in str(e.value)


@pytest.mark.skipif(R.detect_backend() is None, reason="no PDF renderer on this machine")
def test_renders_real_pdf(tmp_path):
    pdf = tmp_path / "pdf" / "t.pdf"; pdf.parent.mkdir(); tiny_pdf(pdf)
    out = tmp_path / "out"
    pngs = R.render(str(pdf), [1], 72, str(out))
    assert len(pngs) == 1
    with open(pngs[0], "rb") as f:
        assert f.read(8) == b"\x89PNG\r\n\x1a\n"


@pytest.mark.skipif(R.detect_backend() != "swift", reason="needs the Swift backend")
def test_two_pages_and_out_of_range(tmp_path):
    pdf = tmp_path / "pdf" / "t.pdf"; pdf.parent.mkdir(); tiny_pdf(pdf)
    assert len(R.render(str(pdf), [1, 2], 72, str(tmp_path / "o"), backend="swift")) == 2
    with pytest.raises(SystemExit) as e:
        R.render(str(pdf), [3], 72, str(tmp_path / "o2"), backend="swift")
    assert "out of range" in str(e.value)


def test_resolve_pdf_by_library_key(tmp_path, monkeypatch):
    # regression (24 Dec): resolve_pdf used a missing paths.LIBRARY and crashed on a library key
    (tmp_path / "somekey").mkdir()
    (tmp_path / "somekey" / "paper.pdf").write_bytes(b"%PDF-1.4\n")
    monkeypatch.setattr(R.paths, "data_path", lambda name, quiet=False: tmp_path)
    assert R.resolve_pdf("somekey") == str(tmp_path / "somekey" / "paper.pdf")
    with pytest.raises(SystemExit):
        R.resolve_pdf("nokey")
