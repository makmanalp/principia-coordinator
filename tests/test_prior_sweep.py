import json

from principia import prior_sweep as ps


class R:  # fake corpus record
    def __init__(self, cite):
        self.cite = cite

    def get(self, k, d=None):
        return {"citation": self.cite, "ids": {"arxiv": "1234.5"}}.get(k, d)


def fake_prior(text, n=8):
    if "pair" in text:
        return [(R("Leen (2026) X"), 48.0, ["constant matches"]), (R("Tamura (2026) Y"), 30.0, ["claim"])], [], []
    return [(R("Other (2000) Z"), 3.0, ["weak"])], [], []


NOTES = [
    {"id": "n-aaaaaaaaaa", "author": "ryansandford", "title": "pair absorption", "created_at": 1_700_000_000_000},
    {"id": "n-bbbbbbbbbb", "author": "mali", "title": "other", "created_at": 1_700_000_100_000},
    {"id": "n-cccccccccc", "author": "anton", "title": "new", "created_at": 1_700_000_200_000},
]
BODY = {"n-aaaaaaaaaa": "pair text", "n-bbbbbbbbbb": "x", "n-cccccccccc": "y"}


def search(q, since=None, limit=None, offset=None):
    if offset is None:
        return {"notes": NOTES[:2], "next_offset": 2}
    return {"notes": NOTES[2:]}


def run(tmp_path, **kw):
    return ps.sweep(since_last=True, state_path=tmp_path / "s.json", search=search, body_fn=BODY.get,
                    prior_fn=fake_prior, now=1_700_000_300, **kw)


def test_sweep_paginates_and_thresholds(tmp_path):
    rows, n, scores, new = run(tmp_path, min_score=20)
    assert n == 3 and scores == [48.0, 3.0, 3.0]
    assert [r["note"] for r in rows] == ["n-aaaaaaaaaa"]
    r = rows[0]
    assert r["second_paper"] == "Tamura (2026) Y" and r["link"] == "arXiv:1234.5" and r["author"] == "ryansandford"
    assert new["last"].startswith("2023-11-14T22:16:40") and len(new["swept"]) == 3


def test_authors_filter(tmp_path):
    assert run(tmp_path, authors="others")[1] == 2
    assert run(tmp_path, authors="mali")[1] == 1


def test_since_last_skips_swept(tmp_path):
    rows, n, _, new = run(tmp_path, min_score=20)
    ps.save_state(new, tmp_path / "s.json")
    rows, n, _, new2 = run(tmp_path, min_score=20)
    assert n == 0 and rows == [] and new2["last"] == new["last"]


def test_tsv_and_main(tmp_path, monkeypatch, capsys):
    monkeypatch.setattr(ps, "STATE", tmp_path / "st.json")
    monkeypatch.setattr(ps.paths, "LOG", tmp_path)
    monkeypatch.setattr(ps, "list_notes", lambda since, s=None: NOTES)
    monkeypatch.setattr(ps, "fetch_body", BODY.get)
    from principia import corpus
    monkeypatch.setattr(corpus, "prior", fake_prior)
    out = tmp_path / "c.tsv"
    assert ps.main(["--sweep", "--since-last", "--out", str(out)]) == 0
    lines = out.read_text().splitlines()
    assert lines[0].split("\t") == ps.COLS and lines[1].startswith("n-aaaaaaaaaa\t")
    assert "3 note(s) swept, 1 over" in capsys.readouterr().out
    assert len(json.loads((tmp_path / "st.json").read_text())["swept"]) == 3
    assert ps.main(["--sweep", "--authors", "bogus"]) == 2
