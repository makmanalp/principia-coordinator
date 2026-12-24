import gzip
import json
import shutil
import urllib.error
from email.message import Message
from pathlib import Path

import pytest

from principia import seq

FIXTURE = Path(__file__).parent / "fixtures" / "oeis"


@pytest.fixture
def data(monkeypatch, tmp_path):
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path))
    d = tmp_path / "work" / "data" / "oeis"
    d.mkdir(parents=True)
    for n in seq.FILES:
        (d / f"{n}.gz").write_bytes(gzip.compress((FIXTURE / f"{n}.txt").read_bytes()))
    return d


def ids(res):
    return [
        (m["id"], m["transform"], m["offset"], m["matched"]) for m in res["matches"]
    ]


def test_exact_and_offset(data):
    assert ids(seq.find([1, 2, 4, 8, 16, 32])) == [("A000079", "identity", 0, 6)]
    r = seq.find([8, 13, 21, 34, 55])
    assert ids(r) == [("A000045", "identity", 6, 5)]
    assert r["matches"][0]["url"] == "https://oeis.org/A000045"


def test_residue_counts_regression(data):
    # "edwinhou's counts = Redero's = A076227": surviving classes mod 2^k
    r = seq.find([2, 3, 4, 8, 13, 19, 38, 64])
    assert ids(r) == [("A076227", "identity", 3, 8)]
    assert len(r["matches"][0]["name"]) == seq.NAME_MAX


def test_query_longer_than_stored_terms(data):
    q = [367, 734, 1295, 2114, 4228, 7495, 14990, 27328, 46611]
    assert ids(seq.find(q)) == [("A076227", "identity", 13, 7)]


def test_extra_leading_term(data):
    q = [99, 1, 4, 9, 16, 25, 36]
    assert seq.find(q)["matches"] == []
    assert ids(seq.find(q, transforms=True))[0] == ("A000290", "drop 1 leading", 1, 6)


def test_differences(data):
    q = [2**k - 1 for k in range(1, 11)]
    assert seq.find(q)["matches"] == []
    r = seq.find(q, transforms=True)
    assert ("A000079", "first differences", 1, 9) in ids(r)
    assert r["recurrence"]["formula"].startswith("a(n) = 3*a(n-1) - 2*a(n-2)")


def test_negative_terms(data):
    assert ids(seq.find([-1, 1, -1, 1, -1]))[0][:1] == ("A033999",)
    assert seq.parse_terms(["[-1, 1,", "-1]"]) == [-1, 1, -1]


def test_recurrence_fibonacci():
    r = seq.recurrence([0, 1, 1, 2, 3, 5, 8, 13])
    assert r == {
        "order": 2,
        "coefficients": [1, 1],
        "formula": "a(n) = a(n-1) + a(n-2) for n >= 2 (n from 0)",
        "gf": "(x) / (1 - x - x^2)",
    }


def test_recurrence_rejects_noise():
    assert seq.recurrence([3, 1, 4, 1, 5, 9, 2, 6, 5, 3]) is None
    assert seq.recurrence([1, 1, 1, 2, 3, 4, 8, 13, 19, 38, 64, 128]) is None


def test_no_match(data):
    r = seq.find([3, 1, 4, 1, 5, 9, 2, 6], transforms=True)
    assert r["matches"] == []
    assert seq.render(r) == "seq: no OEIS match"


@pytest.mark.parametrize("q", [[1] * 8, [0, 1, 2, 3, 4, 5], [1, 2, 4, 8]])
def test_trivial_and_short_guard(data, q):
    r = seq.find(q, transforms=True)
    assert r["matches"] == [] and r["notes"]


def test_transforms_invert():
    a = [1, 3, 2, 5, 7, 4, 1, 6]
    assert seq.inverse_euler(seq.euler(a)) == a
    assert seq.mobius(seq.inverse_mobius(a)) == a
    assert seq.binomial(seq.binomial(a), -1) == a
    assert seq.euler([1] * 6) == [1, 2, 3, 5, 7, 11]  # partitions


def test_cli(data, capsys):
    assert seq.main(["find", "1,2,4,8,16", "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["matches"][0]["id"] == "A000079"
    assert seq.main(["find", "-1,1,-1,1,-1", "--limit", "1"]) == 0
    assert "A033999" in capsys.readouterr().out
    assert seq.main(["find", "a,b"]) == 2


def test_index_rebuilt_when_data_changes(data):
    q = [5, 25, 125, 625, 3125]
    assert seq.find(q)["matches"] == []
    text = (FIXTURE / "stripped.txt").read_text() + "A000351 ,1,5,25,125,625,3125,\n"
    (data / "stripped.gz").write_bytes(gzip.compress(text.encode()))
    assert ids(seq.find(q)) == [("A000351", "identity", 1, 5)]


def test_fetch(monkeypatch, tmp_path):
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path))
    seen = []

    def get(url, headers):
        seen.append("If-Modified-Since" in headers)
        if seen[-1]:
            raise urllib.error.HTTPError(url, 304, "nm", Message(), None)
        return gzip.compress(b"A000001 ,1,\n")

    said: list[str] = []
    assert seq.fetch(get, said.append) == 0
    assert seq.fetch(get, said.append) == 0
    assert seen == [False, False, True, True] and "unchanged" in said[-1]


def test_fetch_refused_keeps_data(data):
    before = (data / "stripped.gz").read_bytes()

    def get(url, headers):
        raise urllib.error.HTTPError(url, 403, "Forbidden", Message(), None)

    said: list[str] = []
    assert seq.fetch(get, said.append) == 1
    assert "--from" in said[0] and (data / "stripped.gz").read_bytes() == before
    assert seq.fetch(lambda u, h: b"<html>", said.append) == 1
    assert (data / "stripped.gz").read_bytes() == before


def test_import_from_browser_download(monkeypatch, tmp_path):
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(tmp_path / "root"))
    src = tmp_path / "dl"
    src.mkdir()
    shutil.copy(FIXTURE / "stripped.txt", src / "stripped")  # unzipped by the browser
    shutil.copy(FIXTURE / "names.txt", src / "names")
    assert seq.main(["fetch", "--from", str(src)]) == 0
    assert ids(seq.find([1, 4, 9, 16, 25]))[0][0] == "A000290"
