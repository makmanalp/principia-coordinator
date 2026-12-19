"""Rediscovery step 2 (#379): confirm labels, first-seen dates, weekly line, tooling actions. Fixtures only, no network."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

from principia import first_seen as fs
from principia import prior_labels as pl
from principia import rediscovery as rd

A, B, C = "n-aaaaaaaaaa", "n-bbbbbbbbbb", "n-cccccccccc"
NOW = None


def _write(p: Path, text: str) -> None:
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text, encoding="utf-8")


def test_record_requires_who_why_and_valid_ids(tmp_path: Path) -> None:
    for bad in (
        dict(note="x", source="arXiv:1", label="confirmed", who="me", why="same claim"),
        dict(note=A, source="arXiv:1", label="maybe", who="me", why="same claim"),
        dict(note=A, source="arXiv:1", label="confirmed", who="", why="same claim"),
        dict(note=A, source="arXiv:1", label="confirmed", who="me", why=""),
        dict(note=A, source="", label="confirmed", who="me", why="same claim"),
        dict(
            note=A,
            source="arXiv:1",
            label="confirmed",
            who="me",
            why="same claim",
            kind="note",
        ),
    ):
        with pytest.raises(ValueError):
            pl.record(tmp_path, **bad)  # ty: ignore[invalid-argument-type]
    assert not pl.labels_path(tmp_path).exists()  # nothing written by a refused label


def test_latest_label_wins_and_source_spellings_match(tmp_path: Path) -> None:
    pl.record(
        tmp_path,
        A,
        "https://doi.org/10.5281/zenodo.123",
        "unsure",
        "ann",
        "need to read",
    )
    pl.record(
        tmp_path, A, "doi:10.5281/zenodo.123", "confirmed", "bob", "same theorem 2"
    )
    lab = pl.read_labels(tmp_path)
    assert len(lab) == 1 and next(iter(lab.values()))["label"] == "confirmed"
    assert next(iter(lab.values()))["who"] == "bob"


def test_queue_collects_three_origins_and_never_confirms(tmp_path: Path) -> None:
    _write(
        tmp_path / "log" / "prior_sweep_judged.jsonl",
        json.dumps({"note": B, "link": "arXiv:1111.1111", "verdict": "false"}) + "\n",
    )
    _write(
        tmp_path / "log" / "prior_sweep_candidates.tsv",
        "note\tauthor\ttitle\tscore\tbest_paper\tlink\n"
        f"{A}\tann\tt\t41.0\tP (2020) T\thttps://doi.org/10.1/aa\n"
        f"{B}\tbob\tt\t50.0\tQ (2019) U\tarXiv:1111.1111\n",
    )  # B's pair is already judged
    _write(
        tmp_path / "work" / "prior-sweep" / "internal.tsv",
        "note\tauthor\tearlier\tscore\tcited\n"
        f"{B}\tbob\t{A}\t30\tno\n"
        f"{C}\tcat\t{A}\t30\tyes\n"  # cited: not a candidate
        f"{C}\tcat\t{B}\t5\tno\n",  # below the score floor
    )
    _write(
        tmp_path / "work" / "corpus" / "PRIOR-NEW.md",
        "## 2026-12-18\n\n- [35] n-dddddddddd @dan -> Smith (2021) A title with -> arrows https://arxiv.org/abs/2101.00001\n",
    )
    q = pl.queue(tmp_path)
    assert [(c.note, c.origin) for c in q] == [
        ("n-dddddddddd", "digest"),
        (A, "lit"),
        (B, "internal"),
    ] or sorted((c.note, c.origin) for c in q) == sorted(
        [("n-dddddddddd", "digest"), (A, "lit"), (B, "internal")]
    )
    assert q[0].score >= q[-1].score
    assert all(c.label == "" for c in q)
    pl.record(tmp_path, A, "https://doi.org/10.1/aa", "not", "ann", "different object")
    assert A not in {c.note for c in pl.queue(tmp_path)}  # decided leaves the queue
    pl.record(tmp_path, B, A, "unsure", "bob", "later")
    assert [c.note for c in pl.queue(tmp_path, unsure=True)] == [B]


def test_confirmed_label_becomes_an_item_and_not_drops_a_verdict() -> None:
    judged = [
        {
            "note": A,
            "link": "arXiv:1709.02979",
            "paper": "P (2019) T",
            "verdict": "same",
        }
    ]
    labels = {
        (A, pl.source_key("arXiv:1709.02979")): {
            "label": "not",
            "source": "arXiv:1709.02979",
            "kind": "paper",
        },
        (B, A): {"label": "confirmed", "source": A, "kind": "note"},
        (C, "arxiv:2101.00001"): {
            "label": "confirmed",
            "source": "arXiv:2101.00001",
            "kind": "paper",
        },
    }
    j, c, n = rd.apply_labels(judged, [], labels)
    assert (
        [r["note"] for r in j] == [C]
        and j[0]["verdict"] == "same"
        and j[0]["origin"] == "label"
    )
    assert c == [
        {
            "title": "label",
            "earlier": A,
            "later": [B],
            "related": False,
            "origin": "label",
        }
    ]
    assert n == {"label_not": 1, "label_confirmed": 2}


def test_unsure_label_keeps_the_old_verdict() -> None:
    judged = [{"note": A, "link": "arXiv:1709.02979", "verdict": "same"}]
    j, _, n = rd.apply_labels(
        judged,
        [],
        {(A, pl.source_key("arXiv:1709.02979")): {"label": "unsure", "source": "x"}},
    )
    assert j == judged and n == {"label_unsure": 1}


def test_findable_compares_days_not_today() -> None:
    assert fs.findable("2026-12-14", "2026-12-03 10:00") == "no"
    assert (
        fs.findable("2026-12-03", "2026-12-03 23:00") == "yes"
    )  # same day counts as findable
    assert fs.findable("", "2026-12-03") == "unknown"


def test_first_seen_added_tsv_and_note_date_and_git(tmp_path: Path) -> None:
    f = fs.FirstSeen(
        {"doi:10.5281/zenodo.99999": "2026-12-20"}, repo=tmp_path, use_git=False
    )
    assert f("paper", "https://doi.org/10.5281/zenodo.99999") == (
        "2026-12-20",
        "added.tsv",
    )
    assert f("paper", "arXiv:1111.1111") == ("", "")
    assert f("note", A, "2026-12-09 18:00") == ("2026-12-09", "note_date")
    repo = tmp_path / "r"
    (repo / "work" / "corpus").mkdir(parents=True)
    g = lambda *a: subprocess.run(
        ["git", "-c", "user.email=t@t", "-c", "user.name=t", *a],
        cwd=repo,
        check=True,
        capture_output=True,
        env={
            "GIT_AUTHOR_DATE": "2026-12-10T10:00:00",
            "GIT_COMMITTER_DATE": "2026-12-10T10:00:00",
            "PATH": "/usr/bin:/bin:/usr/local/bin:/opt/homebrew/bin",
        },
    )  # noqa: E731
    g("init", "-q")
    (repo / "work/corpus/INDEX.jsonl").write_text(
        '{"key": "x", "doi": "10.5281/zenodo.424242"}\n'
    )
    g("add", "work/corpus/INDEX.jsonl")
    g("commit", "-qm", "c1")
    assert fs.git_first_date("424242", repo) == "2026-12-10"
    assert fs.git_first_date("777777", repo) == ""
    assert (
        fs.FirstSeen({}, repo=repo)("paper", "https://doi.org/10.5281/zenodo.424242")[0]
        == "2026-12-10"
    )


def test_paper_added_after_the_note_is_not_indexed_and_a_vocab_gap_names_source_terms() -> (
    None
):
    notes = {A: ("2026-12-03 10:00", "ann"), C: ("2026-12-15 10:00", "cat")}
    judged = [
        {
            "note": A,
            "author": "ann",
            "link": "https://doi.org/10.5281/zenodo.55555",
            "paper": "Z (2026) T",
            "verdict": "same",
        },
        {
            "note": C,
            "author": "cat",
            "link": "https://doi.org/10.5281/zenodo.66666",
            "paper": "Y (2026) U",
            "verdict": "special",
        },
    ]
    seen = {"10.5281/zenodo.55555": "2026-12-14", "10.5281/zenodo.66666": "2026-12-01"}
    first = lambda kind, src, d: next(
        ((v, "test") for k, v in seen.items() if k in src), ("", "")
    )  # noqa: E731
    items, _ = rd.build_items(judged, [], [], [], rd.Meta(None), notes, None, first)
    by = {i.later: i for i in items}
    assert (
        by[A].findable == "no"
        and by[A].why_missed == "not_indexed"
        and by[A].first_seen == "2026-12-14"
    )
    assert by[C].findable == "yes" and by[C].why_missed != "not_indexed"


def test_missing_terms_are_source_side_only() -> None:
    got = rd.missing_terms(
        "orbit parity vector", "hausdorff dimension hausdorff orbit adic"
    )
    assert got[0] == "hausdorff" and "orbit" not in got and "parity" not in got


def test_weekly_line_and_actions() -> None:
    mk = lambda later, why, fnd, src: rd.Item(
        later=later,
        later_date="2026-12-09 10:00",
        why_missed=why,
        findable=fnd,
        source=src,
        first_seen="2026-12-14",
    )  # noqa: E731
    items = [
        mk(A, "not_indexed", "no", "zenodo:1"),
        mk(B, "not_indexed", "no", "zenodo:1"),
        mk(C, "vocab_gap", "yes", "zenodo:2"),
    ]
    items[2].extra["source_terms"] = ["hausdorff", "adic"]
    rows = rd.weekly(
        items,
        {f"n{i}": "2026-12-09 10:00" for i in range(60)},
        {f"n{i}": "2026-12-09 10:00" for i in range(60)},
        2,
    )
    line = rd.weekly_line(rows, items, queued=4)
    assert (
        line.startswith("week 2026-12-07: 3 of 60")
        and "findable at posting 1/3" in line
        and line.endswith("4 to label")
    )
    acts = rd.actions(items)
    assert (
        acts[0].startswith("not_indexed (2)")
        and "zenodo:1 x2" in acts[0]
        and "2026-12-14" in acts[0]
    )
    assert "hausdorff" in acts[1] and A not in " ".join(
        acts
    )  # ids of notes appear only where named, no bodies
    assert rd.weekly_line([], [], 0) == "no sweep data"


def test_label_cli_and_queue_cli(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    from principia import paths

    monkeypatch.setattr(paths, "data_root", lambda: tmp_path)
    assert (
        rd.main(
            [
                "rediscovery",
                "label",
                A,
                "arXiv:1709.02979",
                "confirmed",
                "--who",
                "sorbet",
                "--why",
                "same claim",
            ]
        )
        == 0
    )
    assert "recorded" in capsys.readouterr().out
    assert (
        rd.main(
            [
                "rediscovery",
                "label",
                A,
                "arXiv:1709.02979",
                "confirmed",
                "--who",
                "sorbet",
                "--why",
                "",
            ]
        )
        == 2
    )
    assert (
        pl.labels_path(tmp_path).read_text().count("\n") == 1
    )  # the refused one was not written
    assert rd.main(["rediscovery", "queue"]) == 0
    assert "Nothing to label" in capsys.readouterr().out


def test_nightly_never_raises(tmp_path: Path) -> None:
    ok, line = rd.nightly(tmp_path / "missing", "2026-12-21", queued=0)
    assert isinstance(ok, bool) and isinstance(line, str)
