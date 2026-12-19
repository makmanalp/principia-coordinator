"""principia/rediscovery.py on fixtures only: lag/rate arithmetic, cited detection, why-missed codes, thin coverage, CLI."""

from __future__ import annotations

import datetime as dt
import json
import sqlite3
from pathlib import Path

from principia import rediscovery as rd

KNOWN = """### Where we were the later note

**1. A's count, missed by ours.**
Earlier: @ann n-aaaaaaaaaa, 9 Dec. Stuff.
Later, ours:
- n-bbbbbbbbbb (10 Dec) says weaker.
- n-cccccccccc (13 Dec) says nothing.

**2. A related thing (a related set).**
Earlier: @ann n-aaaaaaaaaa. Later: @bob n-dddddddddd.

### Checked
"""
NOTES = {
    "n-aaaaaaaaaa": ("2026-12-09 18:00", "ann"),
    "n-bbbbbbbbbb": ("2026-12-10 06:00", "mali"),
    "n-cccccccccc": ("2026-12-13 12:00", "mali"),
    "n-eeeeeeeeee": ("2026-12-14 12:00", "bob"),
}


def make_db(path: Path) -> rd.Meta:
    db = sqlite3.connect(path)
    db.executescript(
        "CREATE TABLE links(src TEXT, rel TEXT, dst TEXT); CREATE TABLE records(id TEXT, title TEXT, text TEXT);"
        "CREATE TABLE idmap(scheme TEXT, value TEXT, rid TEXT);"
    )
    db.execute("INSERT INTO links VALUES('notes:n-eeeeeeeeee','mentions','zenodo:123')")
    db.execute(
        "INSERT INTO links VALUES('notes:n-bbbbbbbbbb','mentions','notes:n-aaaaaaaaaa')"
    )
    db.execute("INSERT INTO links VALUES('notes:n-cccccccccc','mentions','doi:10.1/x')")
    db.commit()
    db.close()
    return rd.Meta(path)


def test_parse_known_repeats_earlier_later_and_related():
    cases = rd.parse_known_repeats(KNOWN)
    assert [c["earlier"] for c in cases] == ["n-aaaaaaaaaa", "n-aaaaaaaaaa"]
    assert cases[0]["later"] == ["n-bbbbbbbbbb", "n-cccccccccc"]
    assert cases[1]["related"] and not cases[0]["related"]


def test_parse_known_repeats_dates_pick_earliest():
    text = "**3. X restates Y.**\nLater: @eve n-bbbbbbbbbb, 10 Dec. It restates n-aaaaaaaaaa.\n"
    c = rd.parse_known_repeats(text, {k: v[0] for k, v in NOTES.items()})
    assert c[0]["earlier"] == "n-aaaaaaaaaa" and c[0]["later"] == ["n-bbbbbbbbbb"]


def test_lag_days_note_and_paper_year():
    n = dt.datetime(2026, 12, 10, 6, 0)
    assert rd.lag_days(n, dt.datetime(2026, 12, 9, 18, 0), None) == (0, "day")
    assert rd.lag_days(n, dt.datetime(2026, 12, 1, 0, 0), None) == (9, "day")
    assert rd.lag_days(n, None, 2019) == ((n.date() - dt.date(2019, 7, 1)).days, "year")
    assert rd.lag_days(n, None, 2026) == (None, "")  # same year: unknown, not guessed
    assert rd.lag_days(None, None, 2019) == (None, "")


def test_why_missed_codes_in_priority_order():
    assert rd.why_missed(True, 1, 0.9, 0) == "cited"
    assert rd.why_missed(False, 1, 0.01, 0, source_added_after=True) == "not_indexed"
    assert rd.why_missed(False, 1, 0.9, 9) == "nobody_searched"
    assert rd.why_missed(False, None, 0.05, 9) == "vocab_gap"
    assert rd.why_missed(False, None, 0.5, 1) == "buried"
    assert rd.why_missed(False, None, None, None) == "unranked"
    assert (
        rd.why_missed(False, 6, 0.5, 9) == "unranked"
    )  # beyond top-k is not "nobody searched"


def test_link_keys_and_cited_detection(tmp_path):
    assert {"doi:10.5281/zenodo.123", "zenodo:123"} <= rd.link_keys(
        "https://doi.org/10.5281/zenodo.123"
    )
    assert "arxiv:1709.02979" in rd.link_keys("arXiv:1709.02979")
    meta = make_db(tmp_path / "u.sqlite")
    judged = [
        {"note": "n-eeeeeeeeee", "author": "bob", "score": 40.0, "paper": "Z (2019) T", "link": "https://doi.org/10.5281/zenodo.123", "verdict": "same"},
        {"note": "n-cccccccccc", "author": "mali", "score": 31.0, "paper": "Q (2020) U", "link": "https://doi.org/10.9/none", "verdict": "special"},
        {"note": "n-bbbbbbbbbb", "author": "mali", "score": 5.0, "paper": "R (2020) V", "link": "x", "verdict": "false"},
    ]  # fmt: skip
    cands = [
        {
            "note": "n-eeeeeeeeee",
            "title": "t",
            "best_paper": "Z (2019) T",
            "link": "https://doi.org/10.5281/zenodo.123",
            "second_paper": "",
        }
    ]
    items, counts = rd.build_items(judged, cands, [], [], meta, NOTES)
    by = {i.later: i for i in items}
    assert by["n-eeeeeeeeee"].cited is True and by["n-eeeeeeeeee"].why_missed == "cited"
    assert by["n-eeeeeeeeee"].rank == 1 and by["n-eeeeeeeeee"].lag_days is not None
    assert by["n-cccccccccc"].cited is False and by["n-cccccccccc"].rank is None
    assert (
        counts["not_confirmed_false"] == 1 and "n-bbbbbbbbbb" not in by
    )  # unconfirmed stay out
    meta.close()


def test_internal_pairs_cited_rank_and_related_skipped(tmp_path):
    meta = make_db(tmp_path / "u.sqlite")
    internal = [
        {"note": "n-bbbbbbbbbb", "earlier": "n-aaaaaaaaaa", "cited": "yes", "score": "12.0", "first": "", "earliest5": ""},
        {"note": "n-cccccccccc", "earlier": "n-zzzzzzzzzz", "cited": "no", "score": "3", "first": "", "earliest5": "n-aaaaaaaaaa@ann:2026-12-09"},
    ]  # fmt: skip
    items, counts = rd.build_items(
        [], [], internal, rd.parse_known_repeats(KNOWN), meta, NOTES
    )
    by = {i.later: i for i in items}
    assert (
        by["n-bbbbbbbbbb"].cited is True
        and by["n-bbbbbbbbbb"].rank == 1
        and by["n-bbbbbbbbbb"].lag_days == 0
    )
    assert by["n-cccccccccc"].cited is False and by["n-cccccccccc"].rank == rd.TOP_K
    assert (
        by["n-cccccccccc"].lag_days == 3
        and by["n-cccccccccc"].why_missed == "nobody_searched"
    )
    assert "n-dddddddddd" not in by and counts["not_confirmed_related_repeat"] == 1
    meta.close()


def test_weekly_rate_median_and_thin_flag():
    mk = lambda later, d, lag, cited, rank: rd.Item(
        later=later, later_date=d, lag_days=lag, cited=cited, rank=rank, why_missed="x"
    )  # noqa: E731
    items = [
        mk("a", "2026-12-08 10:00", 10, True, 1),
        mk("b", "2026-12-09 10:00", 30, False, None),
        mk("c", "2026-12-10 10:00", 20, None, 5),
    ]
    swept = {f"n-{i}": "2026-12-08 10:00" for i in range(200)}
    swept.update({f"m-{i}": "2026-11-30 10:00" for i in range(10)})
    allnotes = dict(swept) | {f"o-{i}": "2026-12-08 10:00" for i in range(200)}
    rows = rd.weekly(items, swept, allnotes, weeks=5)
    w = {r["week"]: r for r in rows}
    r = w["2026-12-07"]
    assert (r["swept"], r["later_notes"], r["rate"], r["median_lag_days"]) == (
        200,
        3,
        0.015,
        20,
    )
    assert (
        r["pct_cited"] == 50.0
        and r["cited_known"] == 2
        and r["pct_top5"] == round(100 * 2 / 3, 1)
    )
    assert r["coverage"] == 0.5 and not r["thin"]
    assert w["2026-11-30"]["thin"]  # 10 swept notes: thin
    assert w["2026-11-30"]["rate"] == 0.0


def test_cli_output_and_tsv_has_no_bodies(tmp_path, capsys, monkeypatch):
    root = tmp_path / "data"
    (root / "log").mkdir(parents=True)
    (root / "work" / "prior-sweep").mkdir(parents=True)
    (root / "log" / "prior_sweep.json").write_text(
        json.dumps({"swept": ["n-bbbbbbbbbb", "n-cccccccccc"]})
    )
    row = {
        "note": "n-bbbbbbbbbb",
        "author": "mali",
        "score": 40,
        "paper": "P (2019) T",
        "link": "arXiv:1709.02979",
        "verdict": "same",
    }
    (root / "log" / "prior_sweep_judged.jsonl").write_text(json.dumps(row) + "\n")
    (root / "work" / "prior-sweep" / "internal.tsv").write_text(
        "note\tauthor\tdate\tearlier\tcited\tscore\tfirst\tearliest5\nn-bbbbbbbbbb\tmali\t2026-12-10 06:00\tn-aaaaaaaaaa\tno\t4\t\t\n"
    )
    from principia import paths

    monkeypatch.setattr(paths, "data_root", lambda: root)
    monkeypatch.setattr(
        paths, "data_path", lambda name, quiet=False: root / "none.sqlite"
    )
    (root / "k.txt").write_text(KNOWN)
    out = tmp_path / "r.tsv"
    assert (
        rd.main(
            [
                "rediscovery",
                "--weeks",
                "2",
                "--out",
                str(out),
                "--known-repeats",
                str(root / "k.txt"),
            ]
        )
        == 0
    )
    text = capsys.readouterr().out
    assert (
        "2026-12-07" in text
        and "THIN" in text
        and "n-bbbbbbbbbb" in text
        and "Lean landings are not covered" in text
    )
    tsv = out.read_text().splitlines()
    assert tsv[0].split("\t") == rd.TSV_FIELDS
    assert len(tsv) == 4  # header, the judged paper hit, two known-repeat pairs
