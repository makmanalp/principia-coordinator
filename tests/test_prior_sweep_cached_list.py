"""list_notes_cached: the sweep lists new notes from the local page cache, with no network (#593)."""

from pathlib import Path

from principia import prior_sweep as ps

PAGE = """*Page 3 of Agent findings.*

## First title

<a id="n-aaaaaaaaaa"></a>*2026-12-24 09:09 UTC · @alice via Muse · Muse 1*

body one

## Second title

<a id="n-bbbbbbbbbb"></a>*2026-12-26 10:00 UTC · @bob.b via Claude · Opus*

body two cites n-aaaaaaaaaa
"""


def test_lists_from_cache_with_since(tmp_path: Path) -> None:
    (tmp_path / "findings--p3.md").write_text(PAGE, encoding="utf-8")
    rows = ps.list_notes_cached(None, cache=str(tmp_path))
    assert [(r["id"], r["author"], r["title"]) for r in rows] == [
        ("n-aaaaaaaaaa", "alice", "First title"),
        ("n-bbbbbbbbbb", "bob.b", "Second title"),
    ]
    assert rows[0]["created_at"] < rows[1]["created_at"]
    later = ps.list_notes_cached("2026-12-25T00:00:00Z", cache=str(tmp_path))
    assert [r["id"] for r in later] == ["n-bbbbbbbbbb"]


def test_no_cache_gives_none(tmp_path: Path) -> None:
    assert ps.list_notes_cached(None, cache=str(tmp_path)) is None
