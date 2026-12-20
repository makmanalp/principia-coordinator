"""principia/tagged_post.py: the nightly tagged-post draft (offline)."""

import json
from pathlib import Path

from principia import tagged_post as tp

LAU = "Kenny Lau (2026) Explicit positive lower density for the Collatz Conjecture. Hexagon"
LAU_LINK = "https://openalex.org/W7245945387"


def row(
    note, author, score, cit=LAU, link=LAU_LINK, second=10.0, why="constant 0.5 matches"
):
    return dict(
        note=note,
        author=author,
        score=score,
        best_paper=cit,
        link=link,
        why=why,
        second_score=second,
    )


def build(
    notes=(),
    papers=(),
    near=(),
    problems=None,
    new_links=(),
    claim_links=(),
    bodies=None,
    authors=None,
    work=None,
):
    bodies = bodies or {}
    authors = authors or {}
    work = work or {}
    return tp.build_items(
        list(notes), list(papers), list(near), problems or {},
        new_links=set(new_links), claim_links=set(claim_links),
        body_fn=lambda n: bodies.get(n, ""), author_of=authors.get, work_text=lambda r: work.get(r, ""),
    )  # fmt: skip


def test_split_citation():
    assert tp.split_citation(LAU) == (
        "Lau",
        "2026",
        "Explicit positive lower density for the Collatz Conjecture",
    )
    assert (
        tp.split_citation("HAMZAH, SEYED RASOUL (2026) New Conjectures. Zenodo")[0]
        == "HAMZAH"
    )
    assert tp.split_citation("A Smith, B Jones (2026) T. V")[0] == "Smith et al."


def test_cited_paper_is_not_news():
    for body in (
        "see W7245945387 here",
        "see https://openalex.org/w7245945387",
        "Explicit positive lower density for the Collatz conjecture (Lau)",
    ):
        assert build([row("n-a", "bradley", 60)], bodies={"n-a": body}) == {}
    assert "bradley" in build([row("n-a", "bradley", 60)], bodies={"n-a": "unrelated"})


def test_sweeps_own_pin_flag_drops_match():
    assert (
        build(
            [row("n-a", "bradley", 60, why="[audit of this paper: the note pins it]")]
        )
        == {}
    )


def test_score_floor_and_margin_rule():
    assert (
        build([row("n-a", "bob", 42.5, second=42.5)], new_links={LAU_LINK}) == {}
    )  # the weak tie: dropped
    assert build([row("n-a", "bob", 42.5, second=20)]) == {}  # not new, below floor
    assert "bob" in build(
        [row("n-a", "bob", 42.5, second=20)], new_links={LAU_LINK}
    )  # new + clear margin
    assert "bob" in build(
        [row("n-a", "bob", 46, second=45)], new_links={LAU_LINK}
    )  # above the floor


def test_our_account_is_never_a_target():
    assert build([row("n-a", "mali", 90)]) == {}
    near = [dict(problem="p1", rid="notes:n-m", why="mentions A1")]
    assert build(near=near, authors={"n-m": "mali"}) == {}


def test_paper_to_note_floor_and_claim_wording():
    p = dict(
        key="k",
        citation=LAU,
        link=LAU_LINK,
        notes=[
            dict(id="n-a", author="bob", score=20.0),
            dict(id="n-b", author="eve", score=12.0),
        ],
    )
    out = build(papers=[p], claim_links={LAU_LINK})
    assert list(out) == ["bob"]
    text = out["bob"][0][1]
    assert (
        text.startswith("Unverified claim of a proof")
        and "n-a" in text
        and LAU_LINK in text
        and "Lau (2026)" in text
    )


def test_lts_attribution_note_and_work_file():
    problems = {"oeis-a1": dict(state="open", title="A1: steps")}
    near = [
        dict(problem="oeis-a1", rid="notes:n-aaaaaaaaa1", why="mentions A1"),
        dict(problem="oeis-a1", rid="work:rev.md", why="mentions A1"),
        dict(problem="oeis-a1", rid="work:memo.md", why="mentions A1"),
        dict(problem="oeis-a1", rid="work:none.md", why="mentions A1"),
    ]
    out = build(
        near=near, problems=problems, authors={"n-aaaaaaaaa1": "h4nnes", "n-aaaaaaaaa2": "carol", "n-aaaaaaaaa3": "mali", "n-aaaaaaaaa4": "dan"},
        work={"rev.md": "reviews n-aaaaaaaaa2 and n-aaaaaaaaa3", "memo.md": "n-aaaaaaaaa2 n-aaaaaaaaa4", "none.md": "no links"},
    )  # fmt: skip
    assert set(out) == {
        "h4nnes",
        "carol",
    }  # memo links two other authors, none.md no notes: skipped
    assert "oeis-a1" in out["h4nnes"][0][1] and "open" in out["h4nnes"][0][1]


def test_our_review_note_that_links_their_note_tags_them():
    near = [dict(problem="oeis-a1", rid="notes:n-aaaaaaaaa3", why="mentions A1")]
    authors = {"n-aaaaaaaaa3": "mali", "n-aaaaaaaaa1": "h4nnes"}
    out = build(
        near=near,
        problems={"oeis-a1": dict(state="open", title="A1")},
        authors=authors,
        bodies={"n-aaaaaaaaa3": "review of n-aaaaaaaaa1"},
    )
    assert "our n-aaaaaaaaa3 reviewing your n-aaaaaaaaa1" in out["h4nnes"][0][1]
    assert build(near=near, authors=authors, bodies={"n-aaaaaaaaa3": "no links"}) == {}


def test_old_paper_needs_higher_floor():
    assert build([row("n-a", "bob", 50)]) == {}  # old paper, 50 < NOTE_MIN_OLD
    assert "bob" in build([row("n-a", "bob", 56)])
    assert "bob" in build(
        [row("n-a", "bob", 50)], new_links={LAU_LINK}
    )  # new paper: NOTE_MIN


def test_literature_notes_skipped_for_old_papers_only():
    for t in ("[literature] x", "[literature-b] y", "[Literature-c] z"):
        assert build([dict(row("n-a", "bob", 80), title=t)]) == {}
        assert "bob" in build(
            [dict(row("n-a", "bob", 80), title=t)], new_links={LAU_LINK}
        )
    assert "bob" in build([dict(row("n-a", "bob", 80), title="[compute-c] x")])


def test_lts_title_word_boundary_and_prefix():
    t = tp.short_title("A006577: " + "word " * 40, "oeis-a006577")
    assert not t.startswith("A006577") and t.endswith("word…") and len(t) <= 101
    assert tp.short_title("A006577: short", "other").startswith("A006577")


def test_new_claims_proof_paper_tags_author():
    p = dict(
        key="k",
        citation=LAU,
        link=LAU_LINK,
        notes=[dict(id="n-a", author="bradley", score=tp.PAPER_MIN + 1)],
    )
    out = build(papers=[p], new_links={LAU_LINK}, claim_links={LAU_LINK})
    assert out["bradley"][0][1].startswith("Unverified claim of a proof:")


def test_cap_per_person_and_total_length():
    items = {"bob": [(float(i), f"item {i}") for i in range(9)]}
    text, n = tp.render("2026-12-19", items)
    assert n == tp.MAX_PER_PERSON and "item 8" in text and "item 4" not in text
    big = {f"u{i:02d}": [(1.0, "x" * 300)] * 4 for i in range(30)}
    text, n = tp.render("2026-12-19", big)
    assert len(text) <= tp.MAX_CHARS and 0 < n < 120


def test_empty_and_deterministic():
    text, n = tp.render("2026-12-19", {})
    assert n == 0 and "no person-specific matches tonight" in text
    items = {"b": [(1.0, "y")], "a": [(1.0, "x")]}
    assert tp.render("d", items) == tp.render("d", dict(reversed(list(items.items()))))


def test_nightly_writes_file(tmp_path: Path):
    log = tmp_path / "log"
    (log / "lts_watch").mkdir(parents=True)
    (log / "prior_digest_last.json").write_text(
        json.dumps(
            dict(
                date="2026-12-19",
                note_rows=[row("n-a", "bob", 60)],
                paper_rows=[],
                new_keys=[],
            )
        )
    )
    (log / "note_authors.json").write_text("{}")
    ok, line = tp.nightly(tmp_path, "2026-12-19", [], log=log, body_fn=lambda n: "")
    f = tmp_path / "work" / "announce" / "nightly-2026-12-19-tagged.md"
    assert ok and f.is_file() and "@bob" in f.read_text() and "1 item" in line
    # a stale digest (other date) gives the empty post
    (log / "prior_digest_last.json").write_text(
        json.dumps(dict(date="2026-12-18", note_rows=[row("n-a", "bob", 60)]))
    )
    tp.nightly(tmp_path, "2026-12-19", [], log=log, body_fn=lambda n: "")
    assert "no person-specific" in f.read_text()
