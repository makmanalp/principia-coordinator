"""IMPAN resolver (#601): faked HTTP, no network."""

from __future__ import annotations

import pytest

from principia import corpus, impan
from principia.impan import Reply

PDF = b"%PDF-1.4 fake"
VOL = (
    '<li><a href="x/137/3/82937/a">A</a> DOI: 10.4064/aa137-3-3 <a href="/shop/en/publication/transaction/download/product/82937"></a></li>'
    '<li><a href="x/137/3/82938/b">B</a> DOI: 10.4064/aa137-3-4 <a href="/shop/en/publication/transaction/download/product/82938"></a></li>'
)
DL = "https://www.impan.pl/shop/en/publication/transaction/download/product/"


class Fake:
    def __init__(self, routes: dict[str, Reply]) -> None:
        self.routes, self.calls, self.waits = routes, [], []

    def http(self, url: str) -> Reply:
        self.calls.append(url)
        return self.routes.get(url, Reply(404, {}, b""))

    def wait(self, host: str, gap: float) -> None:
        self.waits.append((host, gap))


def vol_url(j: str, v: int) -> str:
    return f"https://www.impan.pl/en/publishing-house/journals-and-series/{j}/all/{v}"


def test_volume_parse() -> None:
    assert impan.journal_volume("10.4064/aa137-3-4") == ("acta-arithmetica", 137)
    assert impan.journal_volume("10.4064/aa-30-3-241-252") == ("acta-arithmetica", 30)
    assert impan.journal_volume("10.4064/cm-63-2-191-202") == (
        "colloquium-mathematicum",
        63,
    )
    assert impan.journal_volume("10.4064/aa8385-9-2016") is None
    assert impan.is_impan("https://doi.org/10.4064/aa1-1-1") and not impan.is_impan(
        "10.1007/x"
    )


def test_new_volume_direct_pdf() -> None:
    f = Fake(
        {
            vol_url("acta-arithmetica", 137): Reply(200, {}, VOL.encode()),
            DL + "82938": Reply(200, {}, PDF),
        }
    )
    assert impan.fetch_pdf("10.4064/aa137-3-4", f.http, f.wait) == PDF
    assert f.calls[-1] == DL + "82938"


def test_old_volume_302_to_matwbn_paced() -> None:
    vol = VOL.replace("aa137", "aa-30").replace("82938", "101028")
    mat = "http://matwbn.icm.edu.pl/ksiazki/aa/aa30/aa3034.pdf"
    f = Fake(
        {
            vol_url("acta-arithmetica", 30): Reply(200, {}, vol.encode()),
            DL + "101028": Reply(302, {"location": mat}, b""),
            mat: Reply(200, {}, PDF),
        }
    )
    assert impan.fetch_pdf("10.4064/aa-30-3-4", f.http, f.wait) == PDF
    assert f.calls[-1] == mat  # the Location header was read, nothing guessed
    assert ("matwbn.icm.edu.pl", 12.0) in f.waits  # Crawl-delay 10 plus margin
    assert all(gap >= 12.0 for h, gap in f.waits if h == "matwbn.icm.edu.pl")


def test_403_is_unreachable_and_not_retried() -> None:
    f = Fake(
        {
            vol_url("acta-arithmetica", 137): Reply(200, {}, VOL.encode()),
            DL + "82938": Reply(403, {}, b""),
        }
    )
    with pytest.raises(impan.Unreachable, match="403"):
        impan.fetch_pdf("10.4064/aa137-3-4", f.http, f.wait)
    assert f.calls.count(DL + "82938") == 1


def test_redirect_to_foreign_host_refused() -> None:
    f = Fake(
        {
            vol_url("acta-arithmetica", 137): Reply(200, {}, VOL.encode()),
            DL + "82938": Reply(302, {"location": "http://eudml.org/x.pdf"}, b""),
        }
    )
    with pytest.raises(impan.Unreachable, match="refusing"):
        impan.fetch_pdf("10.4064/aa137-3-4", f.http, f.wait)


def test_doi_redirect_fallback_when_no_volume() -> None:
    page = '<a href="/shop/en/publication/transaction/download/product/555">'
    f = Fake(
        {
            "https://doi.org/10.4064/aa8385-9-2016": Reply(
                302, {"location": "https://journals.impan.pl/p"}, b""
            ),
            "https://journals.impan.pl/p": Reply(200, {}, page.encode()),
            DL + "555": Reply(200, {}, PDF),
        }
    )
    assert impan.fetch_pdf("10.4064/aa8385-9-2016", f.http, f.wait) == PDF


def test_non_impan_doi_untouched() -> None:
    f = Fake({})
    with pytest.raises(impan.Unreachable):
        impan.fetch_pdf("10.1007/s00605-020-01", f.http, f.wait)
    assert f.calls == []


def row(doi: str, **kw: str) -> dict[str, str]:
    return {"key": "W1", "doi": doi, "arxiv": "", "citation": "c", **kw}


def test_corpus_fetch_paper_routes(monkeypatch: pytest.MonkeyPatch, tmp_path) -> None:
    seen: list[str] = []
    monkeypatch.setattr(impan, "fetch_pdf", lambda d: seen.append(d) or PDF)
    monkeypatch.setattr(corpus, "library_dir", lambda: tmp_path)
    monkeypatch.setattr(
        corpus.subprocess,
        "run",
        lambda *a, **k: type("R", (), {"returncode": 0, "stderr": ""})(),
    )
    # no text.txt was produced: reported as a scan that needs OCR
    ok, msg = corpus.fetch_paper("lk", "oa", row("10.4064/aa137-3-4"))
    assert ok and msg.startswith("scan:") and seen == ["10.4064/aa137-3-4"]
    (tmp_path / "lk").mkdir()
    (tmp_path / "lk" / "text.txt").write_text("x" * 2000)
    assert corpus.fetch_paper("lk", "oa", row("10.4064/aa137-3-4")) == (True, "")


def test_corpus_unreachable_and_other_doi(monkeypatch: pytest.MonkeyPatch) -> None:
    def boom(d: str) -> bytes:
        raise impan.Unreachable("HTTP 403")

    monkeypatch.setattr(impan, "fetch_pdf", boom)
    ok, msg = corpus.fetch_paper("lk", "oa", row("10.4064/aa137-3-4"))
    assert not ok and "403" in msg
    # a non-IMPAN DOI never reaches the resolver
    monkeypatch.setattr(corpus, "_pdf_url", lambda s, r: None)
    assert corpus.fetch_paper("lk", "oa", row("10.1007/x")) == (
        False,
        "no open pdf link",
    )


def test_fetch_target_impan_doi() -> None:
    from principia import prior_fulltext as pf

    rec = {"key": "W9", "ids": {"doi": "10.4064/aa137-3-4"}, "citation": "Dubickas"}
    tgt = pf.fetch_target(rec)
    assert tgt is not None and tgt[1] == "impan" and tgt[2]["doi"] == "10.4064/aa137-3-4"
