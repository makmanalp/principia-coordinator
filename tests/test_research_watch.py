"""Offline regression tests for the local source watch."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from principia import research_watch as rw

ATOM = """<feed xmlns="http://www.w3.org/2005/Atom"><entry><title>Collatz cycles</title>
<link rel="self" href="https://example.org/feed"/><link href="https://example.org/a"/>
<author><name>Example</name></author><updated>v1</updated></entry></feed>"""


def test_status_retry_and_digest(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(
        rw,
        "SOURCES",
        {
            "mathoverflow": "https://example.org/feed",
            "anonymath": "https://example.org/q",
        },
    )
    texts = {"https://example.org/feed": ATOM, "https://example.org/q": '{"items":[]}'}
    calls = []

    def run(day: str) -> dict:
        def read(url: str) -> str:
            calls.append(url)
            return texts[url]

        return rw.refresh(tmp_path, day, read, lambda _: None)

    first = run("2026-12-01")
    assert first["anonymath"]["count"] == 0
    assert rw.digest(first, "2026-12-01")[1] == "2/2 checked, 0 changes, 0 shortlisted"
    assert run("2026-12-01") == first and len(calls) == 2
    texts["https://example.org/feed"] = "<html>throttled</html>"
    error = run("2026-12-02")
    assert not rw.digest(error, "2026-12-02")[0]
    assert error["mathoverflow"]["success"] == "2026-12-01"
    assert next(rw.records(error))["author"] == "Example"
    texts["https://example.org/feed"] = ATOM.replace("v1", "v2")
    fixed = run("2026-12-02")
    assert len(calls) == 5
    ok, line, block = rw.digest(fixed, "2026-12-02")
    assert ok and "1 changes" in line and "updated" in block
    assert "https://example.org/a" in block
    assert not rw.digest(run("2026-12-03"), "2026-12-03")[2].count("(updated)")


def test_wiki_reports_and_records_keep_distinct_ids() -> None:
    rows = list(
        rw.parse(
            "lts-failures",
            json.dumps(
                {
                    "items": [
                        dict(strategy=s, kind="gap", breaks_at="missing estimate")
                        for s in ["A", "B"]
                    ]
                }
            ),
        )
    )
    assert rows[0]["key"] != rows[1]["key"]
    assert rows[0]["url"] == rows[1]["url"]
    assert "missing estimate" in rows[0]["title"]
    for source in ("barina-records", "roosendaal"):
        table = "<tr><td>1</td><td>2</td></tr><tr><td>2</td><td>3</td></tr>"
        assert [x["key"] for x in rw.parse(source, table)] == ["1", "2"]


@pytest.mark.parametrize(
    ("source", "page", "expected"),
    [
        (
            "barina",
            "The convergence of all numbers below 2<sup>71</sup> has been verified. Progress 34%",
            "2^71",
        ),
        ("goransson", "<h1>72 bits checked</h1>", "72 bits"),
        (
            "goldbach-discussions",
            '<a href="/CGandGameEngineLearner/goldbach-proofs/discussions/7">New bound</a>',
            "New bound",
        ),
        (
            "goldbach-issues",
            '[{"html_url":"https://github.com/a/b/issues/1","title":"fix","state":"closed","updated_at":"yesterday","user":{"login":"author"}}]',
            "closed",
        ),
        (
            "goldbach-repos",
            '[{"html_url":"https://github.com/a/b","name":"repo","description":null,"pushed_at":"today","owner":{"login":"owner"}}]',
            "owner",
        ),
        (
            "frontiermath",
            '<a href="/frontiermath/open-problems/test" class="cover-link"></a><span>Solved</span><div><p>Question</p></div>',
            "Solved",
        ),
        (
            "our-proof",
            '<a href="https://arxiv.org/abs/2612.04463">paper</a>',
            "2612.04463",
        ),
        ("lts-papers", '<a href="/p/example"><span>Sample</span></a>', "/p/example"),
        (
            "zulip-maths",
            '<a href="topic/c.html">Collatz</a> (3 messages, latest: today)',
            "3 messages",
        ),
        (
            "erdos-forum",
            '<a class="thread-title" href="/forum/thread/1">1</a><span title="4 posts">',
            "4 posts",
        ),
        (
            "proofatlas",
            "<urlset><url><loc>https://proofatlas.ai/collatz/</loc></url></urlset>",
            "collatz",
        ),
        (
            "palomar",
            '{"entries":[{"id":"p","title":"result","authors":[{"name":"A"}],"version":2,"status":"registered"}]}',
            "v2 registered",
        ),
        (
            "anonymath",
            '{"items":[{"public_id":"ABC","title":"Example"}]}',
            "/papers/ABC",
        ),
        (
            "tao",
            "<rss><channel><item><title>Post</title><link>https://example.org/post</link></item></channel></rss>",
            "Post",
        ),
        ("formal-conjectures", ATOM, "Example"),
    ],
)
def test_metadata(source: str, page: str, expected: str) -> None:
    (row,) = rw.parse(source, page)
    assert expected in " ".join(row.values())


def test_untrusted_link_rejected() -> None:
    with pytest.raises(ValueError):
        list(rw.feed(ATOM.replace("https://example.org/a", "javascript:bad")))


def test_offline_query(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(rw.paths, "LOG", tmp_path)
    monkeypatch.setattr(rw, "SOURCES", {"mathse": "https://example.org/feed"})
    rw.refresh(
        tmp_path / "research_watch", "2026-12-03", lambda _: ATOM, lambda _: None
    )
    assert rw.main(["cycles", "--source", "mathse", "--json"]) == 0
    assert json.loads(capsys.readouterr().out)[0]["author"] == "Example"
    assert rw.main(["--changes", "--json"]) == 0
    assert json.loads(capsys.readouterr().out) == []
