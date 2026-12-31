"""figshare resolver (#611): faked HTTP, no network."""

from __future__ import annotations

import json

import pytest

from principia import corpus, figshare
from principia.impan import Reply

PDF = b"%PDF-1.5 fake"
API = "https://api.figshare.com/v2/articles/35306224"
DL = "https://ndownloader.figshare.com/files/70000001"
S3 = "https://s3-eu-west-1.amazonaws.com/pfigshare-u-files/70000001/paper.pdf?sig=x"


def art(*files: dict) -> bytes:
    return json.dumps({"id": 35306224, "files": list(files)}).encode()


PDF_FILE = {
    "name": "paper.pdf",
    "mimetype": "application/pdf",
    "download_url": DL,
    "is_link_only": False,
}


class Fake:
    def __init__(self, routes: dict[str, Reply]) -> None:
        self.routes, self.calls, self.waits = routes, [], []

    def http(self, url: str) -> Reply:
        self.calls.append(url)
        return self.routes.get(url, Reply(404, {}, b""))

    def wait(self, host: str, gap: float) -> None:
        self.waits.append((host, gap))


def test_article_id_forms() -> None:
    assert figshare.article_id("10.6084/m9.figshare.35306224") == "35306224"
    assert (
        figshare.article_id("https://doi.org/10.6084/M9.FIGSHARE.34692210.v1")
        == "34692210"
    )
    assert (
        figshare.article_id("https://figshare.com/articles/preprint/Title_x/35306224")
        == "35306224"
    )
    assert figshare.article_id("10.5281/zenodo.1") is None and not figshare.is_figshare(
        None
    )


def test_api_then_redirect_to_s3_paced() -> None:
    f = Fake(
        {
            API: Reply(
                200, {}, art({"name": "data.csv", "download_url": "x"}, PDF_FILE)
            ),
            DL: Reply(302, {"location": S3}, b""),
            S3: Reply(200, {}, PDF),
        }
    )
    assert figshare.fetch_pdf("10.6084/m9.figshare.35306224", f.http, f.wait) == PDF
    assert f.calls == [API, DL, S3]
    assert ("api.figshare.com", 1.0) in f.waits and all(g >= 1.0 for _, g in f.waits)


def test_403_unreachable_not_retried() -> None:
    f = Fake({API: Reply(200, {}, art(PDF_FILE)), DL: Reply(403, {}, b"")})
    with pytest.raises(figshare.Unreachable, match="403"):
        figshare.fetch_pdf("10.6084/m9.figshare.35306224", f.http, f.wait)
    assert f.calls.count(DL) == 1


def test_foreign_redirect_refused_and_link_only_skipped() -> None:
    f = Fake(
        {
            API: Reply(200, {}, art(PDF_FILE)),
            DL: Reply(302, {"location": "https://evil.example/x.pdf"}, b""),
        }
    )
    with pytest.raises(figshare.Unreachable, match="refusing"):
        figshare.fetch_pdf("10.6084/m9.figshare.35306224", f.http, f.wait)
    f2 = Fake({API: Reply(200, {}, art({**PDF_FILE, "is_link_only": True}))})
    with pytest.raises(figshare.Unreachable, match="no open pdf"):
        figshare.fetch_pdf("10.6084/m9.figshare.35306224", f2.http, f2.wait)


def test_non_figshare_untouched() -> None:
    f = Fake({})
    with pytest.raises(figshare.Unreachable):
        figshare.fetch_pdf("10.1007/x", f.http, f.wait)
    assert f.calls == []


def row(doi: str) -> dict[str, str]:
    return {"key": "W7250741907", "doi": doi, "arxiv": "", "citation": "Shoukat (2026)"}


def test_corpus_fetch_paper_routes(monkeypatch: pytest.MonkeyPatch, tmp_path) -> None:
    seen: list[str] = []
    monkeypatch.setattr(figshare, "fetch_pdf", lambda d: seen.append(d) or PDF)
    monkeypatch.setattr(corpus, "library_dir", lambda: tmp_path)
    monkeypatch.setattr(
        corpus.subprocess,
        "run",
        lambda *a, **k: type("R", (), {"returncode": 0, "stderr": ""})(),
    )
    (tmp_path / "lk").mkdir()
    (tmp_path / "lk" / "text.txt").write_text("x" * 2000)
    for src in ("oa", "figshare"):
        assert corpus.fetch_paper("lk", src, row("10.6084/m9.figshare.35306224")) == (
            True,
            "",
        )
    assert seen == ["10.6084/m9.figshare.35306224"] * 2


def test_corpus_unreachable_and_no_pdf(monkeypatch: pytest.MonkeyPatch) -> None:
    def boom(d: str) -> bytes:
        raise figshare.Unreachable("api.figshare.com: HTTP 403 (blocked)")

    monkeypatch.setattr(figshare, "fetch_pdf", boom)
    ok, msg = corpus.fetch_paper("lk", "figshare", row("10.6084/m9.figshare.1"))
    assert not ok and "403" in msg and "figshare" in msg

    def nopdf(d: str) -> bytes:
        raise figshare.Unreachable("no open pdf file in this figshare article")

    monkeypatch.setattr(figshare, "fetch_pdf", nopdf)
    ok, msg = corpus.fetch_paper("lk", "figshare", row("10.6084/m9.figshare.1"))
    assert not ok and msg.startswith(
        "no open pdf"
    )  # the sweep lists it no-open-pdf, not unreachable


def test_r2_storage_redirect_allowed() -> None:
    """Smoke fetch of 35306224 on 31 Dec: ndownloader redirected to Cloudflare R2, which the first allow-list refused."""
    r2 = "https://44c1cec316ec56bca76dfd65d2882b20.r2.cloudflarestorage.com/f/70000001?X-Amz-Signature=x"
    f = Fake(
        {
            API: Reply(200, {}, art(PDF_FILE)),
            DL: Reply(302, {"location": r2}, b""),
            r2: Reply(200, {}, PDF),
        }
    )
    assert figshare.fetch_pdf("10.6084/m9.figshare.35306224", f.http, f.wait) == PDF
