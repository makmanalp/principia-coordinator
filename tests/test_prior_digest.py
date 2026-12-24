"""principia/prior_digest.py: nightly prior-art digest (backlog #369), offline fakes."""

import json

import pytest

from principia import prior_digest as pd


@pytest.fixture(autouse=True)
def _state_in_tmp(tmp_path, monkeypatch):
    """nightly() without a state_path writes prior_digest_last.json next to STATE: never into the repo's log/."""
    monkeypatch.setattr(pd, "STATE", tmp_path / "state" / "prior_digest.json")
    (tmp_path / "state").mkdir()


def rec(key, title, abstract="The Collatz map and its stopping time."):
    return {
        "key": key,
        "citation": f"A Smith (2026) {title}. arXiv",
        "abstract": abstract,
        "ids": {"arxiv": "2612.0001"},
    }


def test_papers_vs_notes_filters_offtopic_and_low_scores():
    recs = [
        rec("k1", "Parity vectors"),
        rec(
            "k2", "Ice-nucleating particles in hailstones", "Hailstones form in clouds."
        ),
        rec("k3", "Low match"),
    ]

    def rank(text):
        if "Parity" in text:
            return [dict(id="n-aaa111", author="bob", score=33.0, consts=["0.9659"])]
        return [dict(id="n-bbb222", author="eve", score=4.0, consts=[])]

    out = pd.papers_vs_notes(recs, rank)
    assert [r["key"] for r in out] == ["k1"]
    assert (
        out[0]["notes"][0]["id"] == "n-aaa111" and out[0]["link"] == "arXiv:2612.0001"
    )


def test_nightly_writes_file_without_note_titles_or_bodies(tmp_path):
    (tmp_path / "INDEX.jsonl").write_text(
        "\n".join(
            json.dumps(r) for r in [rec("k1", "Parity vectors"), rec("zz", "Other")]
        )
        + "\n"
    )
    note_rows = [
        dict(
            note="n-ccc333",
            author="amy",
            title="PRIVATE NOTE TITLE",
            score=41.2,
            best_paper="Leen (2025) Pair absorption",
            link="arXiv:2501.1",
            why="BODY TEXT WHY",
        )
    ]
    ok, line = pd.nightly(
        tmp_path,
        ["k1"],
        "2026-12-19",
        note_fn=lambda: (note_rows, 3),
        rank=lambda t: [
            dict(id="n-aaa111", author="bob", score=33.0, consts=["0.9659"])
        ],
    )
    txt = (tmp_path / pd.OUT_NAME).read_text()
    assert ok and "3 notes swept" in line and "1 new papers (1 resemble" in line
    assert (
        "n-ccc333 @amy" in txt
        and "Pair absorption" in txt
        and "n-aaa111 @bob" in txt
        and "0.9659" in txt
    )
    assert "PRIVATE NOTE TITLE" not in txt and "BODY TEXT WHY" not in txt


def test_nights_stack_newest_first_and_same_date_replaced(tmp_path):
    p = tmp_path / pd.OUT_NAME
    for d in ("2026-12-01", "2026-12-02", "2026-12-02"):
        pd.write(p, d, pd.render(d, [], 0, [], 0))
    t = p.read_text()
    assert (
        t.index("## 2026-12-02") < t.index("## 2026-12-01")
        and t.count("## 2026-12-02") == 1
    )
    for i in range(3, 25):
        d = f"2026-12-{i:02d}"
        pd.write(p, d, pd.render(d, [], 0, [], 0))
    assert p.read_text().count("\n## 2026") == pd.KEEP_NIGHTS


def test_a_failing_half_is_reported_not_raised(tmp_path):
    def boom():
        raise OSError("network down")

    ok, line = pd.nightly(tmp_path, [], "2026-12-19", note_fn=boom, rank=lambda t: [])
    assert not ok and "notes half" in line and (tmp_path / pd.OUT_NAME).exists()
    assert (tmp_path / "state" / "prior_digest_last.json").exists()  # not the repo's log/


def test_runs_of_one_day_merge_and_light_rows_reach_the_next_nightly(tmp_path):  # #392
    def note(n, s):
        return {"note": n, "author": "a", "score": s, "best_paper": "P", "link": "u", "why": ""}

    def one(day, n, full, score=40):
        ok, _ = pd.nightly(
            tmp_path, [], day, tmp_path / "state.json", note_fn=lambda: ([note(n, score)], 1), rank=lambda t: [], full=full
        )
        assert ok
        return [r["note"] for r in json.loads((tmp_path / "prior_digest_last.json").read_text())["note_rows"]]

    md = tmp_path / pd.OUT_NAME
    assert one("2026-12-17", "n-night", True) == ["n-night"]
    pd.put_section(md, "2026-12-17", "### Left to Solve watchlist\n\nkept\n", "Left to Solve watchlist")
    one("2026-12-17", "n-noon", False, 39)
    one("2026-12-17", "n-eve", False, 38)
    text = md.read_text()
    assert all(x in text for x in ("n-night", "n-noon", "n-eve", "kept")) and text.count("## 2026-12-17\n") == 1
    assert "3 new note(s) swept" in text
    # the next day's nightly reports what the light runs found, though they are yesterday's
    assert one("2026-12-18", "n-next", True) == ["n-next", "n-noon", "n-eve"]
    assert "n-noon" not in md.read_text().split("## 2026-12-17")[0]  # the md section keeps its own day
    assert one("2026-12-19", "n-later", True) == ["n-later"]


def test_light_run_skips_the_notes_half(tmp_path, monkeypatch):  # 24 Dec: notes half was 530 s of a 964 s light run
    def boom(*a, **k):
        raise AssertionError("a light run must not sweep notes")

    monkeypatch.setattr(pd, "notes_vs_papers", boom)
    ok, line = pd.nightly(tmp_path, [], "2026-12-24", tmp_path / "state.json", rank=lambda t: [], full=False)
    assert ok and line.startswith("0 notes swept") and "sweep worker" not in line


def test_notes_half_sweeps_in_two_processes(tmp_path, monkeypatch):  # #553
    from principia import prior_digest, prior_sweep

    seen = {}

    def fake_sweep(**kw):
        seen.update(kw)
        return [], 0, [], {"last": None, "swept": []}

    monkeypatch.setattr(prior_sweep, "sweep", fake_sweep)
    prior_digest.notes_vs_papers(tmp_path / "state.json")
    assert seen["workers"] == prior_digest.WORKERS == 2
