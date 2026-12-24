"""Atom feed of new finds (principia/atom_feed.py): fake data, no network."""

import json
import sqlite3
import subprocess
import xml.etree.ElementTree as ET
from pathlib import Path

import pytest

from principia import atom_feed as af
from principia import feed_judge as fj

A = "{http://www.w3.org/2005/Atom}"


def rec(key: str, title: str = "On the Collatz map", **kw: object) -> dict:
    return {
        "key": key,
        "citation": f"Ann Author, Bo Writer (2026) {title}. Journal of Tests",
        "year": 2026,
        "ids": {"doi": f"10.1/{key}"},
        "url": f"https://doi.org/10.1/{key}",
        "abstract": "We study the Collatz map. " + "word " * 200,
        **kw,
    }


class World:
    def __init__(self, root: Path) -> None:
        self.c, self.log = root / "work" / "corpus", root / "log"
        self.out = root / "work" / "feed" / "atom.xml"
        self.c.mkdir(parents=True)
        self.log.mkdir()
        self.records: list[dict] = []
        self.triage: dict = {}

    def add(self, key: str, day: str = "2026-12-20", state: str = "untriaged", **kw):
        self.records.append(rec(key, **kw))
        self.triage[key] = {"first_seen": day, "state": state, "note": "PRIVATE-NOTE"}

    def build(self, **kw) -> str:
        lines = "".join(json.dumps(r) + "\n" for r in self.records)
        (self.c / "index_public.jsonl").write_text(lines)
        (self.c / "triage.json").write_text(json.dumps(self.triage))
        return af.build(self.c, self.log, self.out, **kw)

    def entries(self) -> dict[str, ET.Element]:
        root = ET.parse(self.out).getroot()
        return {e.findtext(A + "id") or "": e for e in root.findall(A + "entry")}

    def digest(self, key: str, *notes: tuple[str, str], day: str = "2026-12-21"):
        row = {"key": key, "notes": [{"id": n, "author": a} for n, a in notes]}
        run = {"date": day, "paper_rows": [row]}
        (self.log / "prior_digest_runs.json").write_text(json.dumps([run]))

    def judge(self, key: str, note: str, verdict: str) -> None:
        (self.c / "index_public.jsonl").write_text(
            "".join(json.dumps(r) + "\n" for r in self.records)
        )
        fj.record(self.c, self.log, key, note, verdict, "because", "tester")

    def links(self) -> set[str]:
        return {
            i.removeprefix(af.TAG + "resembles/")
            for i in self.entries()
            if "resembles/" in i
        }


@pytest.fixture
def world(tmp_path: Path) -> World:
    return World(tmp_path)


def test_valid_atom_with_all_three_kinds(world: World) -> None:
    world.add("zenodo.5", ids={"doi": "10.5281/zenodo.5"})
    world.digest("zenodo.5", ("n-0123456789", "mali"))
    lean = {"5": {"checked": "2026-12-22", "files": ["Main.lean"], "decls": {}}}
    (world.c / "zenodo_lean.json").write_text(json.dumps(lean))
    assert world.build().startswith(
        "3 entries (1 papers, 1 paper-note links, 1 with formal"
    )
    feed = ET.parse(world.out).getroot()
    assert feed.tag == A + "feed"
    for tag in ("id", "title", "updated", "author"):
        assert feed.find(A + tag) is not None
    assert feed.findtext(A + "updated") == "2026-12-22T00:00:00Z"
    got = world.entries()
    assert set(got) == {
        af.TAG + "paper/zenodo.5",
        af.TAG + "resembles/zenodo.5/n-0123456789",
        af.TAG + "formal_attached/zenodo:5",
    }
    for e in got.values():
        for tag in ("id", "title", "updated", "link", "summary"):
            assert e.find(A + tag) is not None
    paper = got[af.TAG + "paper/zenodo.5"]
    assert paper.findtext(A + "title") == "On the Collatz map"
    assert paper.findtext(f"{A}author/{A}name") == "Ann Author, Bo Writer"
    summary = paper.findtext(A + "summary") or ""
    assert summary.endswith("...") and len(summary) < af.ABSTRACT_CHARS + 150
    note = got[af.TAG + "resembles/zenodo.5/n-0123456789"]
    hrefs = [ln.get("href") for ln in note.findall(A + "link")]
    assert af.NOTE_URL + "n-0123456789" in hrefs
    assert "Main.lean" in (
        got[af.TAG + "formal_attached/zenodo:5"].findtext(A + "summary") or ""
    )


def test_only_allowlisted_fields_reach_the_feed(world: World) -> None:
    secretish = dict(
        tier="LEAK1",
        pagerank="LEAK2",
        cards=[{"claim": "LEAK3"}],
        text="LEAK4",
        score="LEAK5",
        venue_flag="LEAK6",
        statements=["LEAK7"],
    )
    world.add("W1", state="done", **secretish)
    (world.log / "prior_digest_runs.json").write_text(
        json.dumps(
            [
                {
                    "date": "2026-12-21",
                    "paper_rows": [
                        {
                            "key": "W1",
                            "citation": "LEAK8",
                            "notes": [
                                {
                                    "id": "n-0123456789",
                                    "author": "mali",
                                    "score": "LEAK9",
                                    "consts": ["LEAK10"],
                                    "title": "LEAK11",
                                }
                            ],
                        }
                    ],
                }
            ]
        )
    )
    lean = {"9": {"checked": "2026-12-22", "files": ["A.lean"], "decls": {"LEAK12": 1}}}
    (world.c / "zenodo_lean.json").write_text(json.dumps(lean))
    world.build()
    text = world.out.read_text()
    assert "LEAK" not in text and "PRIVATE-NOTE" not in text
    assert set(af.public_fields(rec("W1", **secretish))) == set(af.PAPER_FIELDS)
    tags = {el.tag.removeprefix(A) for el in ET.fromstring(text).iter()}
    assert tags <= set(
        "feed entry id title subtitle updated published author name link category summary".split()
    )


def test_offtopic_claims_proof_and_off_subject_records_are_left_out(world: World):
    world.add("ok")
    world.add("off", state="offtopic")
    world.add("claim", state="claims-proof")
    world.add("flag", claims_full_proof=True)
    world.add("ice", title="Hailstones", abstract="Cloud ice.")
    world.add("kept", state="done", title="Matrix rigidity", abstract="Rigid.")
    world.records.append(rec("baseline"))  # no first-seen evidence: not news
    world.build()
    assert {i.removeprefix(af.TAG) for i in world.entries()} == {
        "paper/ok",
        "paper/kept",
    }
    text = world.out.read_text()
    assert "offtopic" not in text and "claims-proof" not in text


def test_dates_are_stable_and_a_later_mark_removes_the_entry(world: World) -> None:
    world.add("W1", "2026-12-20")
    world.add("W2", "2026-12-19")
    world.build()
    first = world.out.read_text()
    assert world.build().split(", ")[-1].startswith("0 new")
    assert world.out.read_text() == first
    world.triage["W1"]["first_seen"] = "2026-12-23"
    world.triage["W2"]["state"] = "offtopic"
    world.build()
    got = world.entries()
    assert set(got) == {af.TAG + "paper/W1"}
    assert got[af.TAG + "paper/W1"].findtext(A + "updated") == "2026-12-20T00:00:00Z"


def test_resemblance_survives_the_run_log_being_trimmed(world: World) -> None:
    world.add("W1")
    md = (
        "## 2026-12-19\n\nNew papers that resemble our notes:\n"
        "- A (2026) SECRETTITLE https://doi.org/10.1/W1 <- n-0123456789 @mali [27] shares 0.5\n"
    )
    (world.c / "PRIOR-NEW.md").write_text(md)
    world.build()
    (world.c / "PRIOR-NEW.md").unlink()
    world.build()
    e = world.entries()[af.TAG + "resembles/W1/n-0123456789"]
    assert e.findtext(A + "published") == "2026-12-19T00:00:00Z"
    assert "@mali" in (e.findtext(A + "summary") or "")
    assert "SECRETTITLE" not in world.out.read_text()


def test_cap_keeps_the_newest_and_control_characters_do_not_break_xml(world: World):
    for i in range(af.MAX_ENTRIES + 5):
        world.add(f"k{i:04}", "2026-12-16" if i < 5 else "2026-12-20")
    world.records[10]["abstract"] = "Collatz \x0b\x00 <jats:p>a<b</jats:p>"
    world.build()
    got = world.entries()
    assert len(got) == af.MAX_ENTRIES and af.TAG + "paper/k0000" not in got
    assert "a<b" in (got[af.TAG + "paper/k0010"].findtext(A + "summary") or "")


def test_backfill_dates_from_git_and_skips_the_baseline(
    world: World, tmp_path: Path
) -> None:
    repo = tmp_path / "repo"
    (repo / "work" / "corpus").mkdir(parents=True)
    tsv = repo / "work" / "corpus" / "papers.tsv"

    def git(*args: str, day: str = "") -> None:
        env = {"GIT_AUTHOR_DATE": f"{day}T12:00:00", "PATH": "/usr/bin:/bin"}
        base = ["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@t"]
        subprocess.run([*base, *args], check=True, env=env, capture_output=True)

    git("init", "-q")
    for day, keys in (("2026-12-15", ["old"]), ("2026-12-17", ["old", "new"])):
        tsv.write_text("key\n" + "".join(k + "\n" for k in keys))
        git("add", "work/corpus/papers.tsv")
        git("commit", "-q", "-m", day, "--no-verify", day=day)
    world.records = [rec("old"), rec("new")]
    world.out.parent.mkdir(parents=True)
    world.out.write_text("garbage")
    with pytest.raises(ValueError):
        world.build()
    world.build(backfill=True, git=af.git_runner(repo))
    (only,) = world.entries().values()
    assert only.findtext(A + "published") == "2026-12-17T00:00:00Z"


def test_another_source_of_formal_proofs_needs_only_an_adapter(
    world: World, monkeypatch: pytest.MonkeyPatch
) -> None:
    def github(cdir: Path, records: list[dict]) -> list[af.FormalAttached]:
        link = "https://github.com/x/y"
        return [
            af.FormalAttached("W1", "github", "x/y", link, ["B.lean"], "2026-12-22")
        ]

    monkeypatch.setattr(af, "FORMAL_ADAPTERS", (*af.FORMAL_ADAPTERS, github))
    world.add("W1")
    world.build()
    world.build()  # the id with ":" and "/" survives a re-read
    e = world.entries()[af.TAG + "formal_attached/github:x/y"]
    assert "B.lean" in (e.findtext(A + "summary") or "")
    assert len(world.entries()) == 2


NOTE_A, NOTE_B = "n-aaaaaaaaaa", "n-bbbbbbbbbb"


def test_resemblances_stay_private_by_default(world: World) -> None:
    """Another author's unjudged pair never appears; our own does (user, 24 Dec)."""
    world.add("W1", state="done")
    world.digest("W1", (NOTE_A, "ann"), (NOTE_B, "mali"))
    world.build()
    assert world.links() == {f"W1/{NOTE_B}"}
    assert NOTE_A not in world.out.read_text()


@pytest.mark.parametrize("verdict", ["same", "overlaps"])
def test_positive_verdict_adds_an_entry_and_keeps_ids(
    world: World, verdict: str
) -> None:
    world.add("W1", state="done")
    world.digest("W1", (NOTE_A, "ann"), (NOTE_B, "mali"))
    world.build()
    before = set(world.entries())
    world.judge("W1", NOTE_A, verdict)
    world.build()
    assert before < set(world.entries())
    assert world.links() == {f"W1/{NOTE_A}", f"W1/{NOTE_B}"}
    e = world.entries()[f"{af.TAG}resembles/W1/{NOTE_A}"]
    assert e.findtext(A + "summary") == (
        f"May be related to {NOTE_A} by @ann (automatic match, judged {verdict})"
    )
    own = world.entries()[f"{af.TAG}resembles/W1/{NOTE_B}"]
    assert own.findtext(A + "summary") == (
        f"May be related to {NOTE_B} by @mali (automatic match)"
    )


@pytest.mark.parametrize("verdict", ["different", "noise"])
def test_negative_verdict_never_appears_and_withdraws(
    world: World, verdict: str
) -> None:
    world.add("W1", state="done")
    world.digest("W1", (NOTE_A, "ann"), (NOTE_B, "mali"))
    world.build()  # our own pair is out before anyone judged it
    world.judge("W1", NOTE_A, verdict)
    world.judge("W1", NOTE_B, verdict)
    world.build()
    assert world.links() == set()
    (world.log / "prior_digest_runs.json").unlink()
    world.build()
    assert world.links() == set()


def test_later_verdict_withdraws_after_the_run_log_is_trimmed(world: World) -> None:
    world.add("W1", state="done")
    world.digest("W1", (NOTE_A, "ann"))
    world.judge("W1", NOTE_A, "same")
    world.build()
    row = {"note": NOTE_A, "key": "W1", "verdict": "different"}
    with open(world.log / fj.FILE, "a") as f:
        f.write(json.dumps(row) + "\n")
    (world.log / "prior_digest_runs.json").unlink()
    world.build()
    assert world.links() == set()


def test_sweep_verdict_counts_by_link_and_related_does_not(world: World) -> None:
    world.add("W1", state="done", ids={"doi": "10.1234/w1"}, url="")
    world.add("W2", state="done", ids={"doi": "10.1234/w2"}, url="")
    world.digest("W1", (NOTE_A, "ann"), (NOTE_B, "bo"))
    rows = [
        {"note": NOTE_A, "link": "https://doi.org/10.1234/w1", "verdict": "same"},
        {"note": NOTE_B, "link": "https://doi.org/10.1234/w1", "verdict": "related"},
        {"note": NOTE_B, "link": "https://doi.org/10.1234/w2", "verdict": "same"},
    ]
    (world.log / fj.FILE).write_text("".join(json.dumps(r) + "\n" for r in rows))
    world.build()
    assert world.links() == {f"W1/{NOTE_A}"}


def test_wording_is_neutral(world: World) -> None:
    world.add("W1", state="done")
    world.digest("W1", (NOTE_A, "ann"))
    world.judge("W1", NOTE_A, "overlaps")
    world.build()
    e = world.entries()[f"{af.TAG}resembles/W1/{NOTE_A}"]
    text = " ".join(e.findtext(A + t) or "" for t in ("title", "summary")).lower()
    for word in ("prior art", "scoop", "earlier", "score", "because", "tester"):
        assert word not in text


def test_judge_cli_round_trip(
    world: World, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    root = world.c.parent.parent
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(root))
    db = root / "unified.sqlite"
    con = sqlite3.connect(db)
    con.execute("CREATE TABLE records (id TEXT, title TEXT)")
    con.execute("INSERT INTO records VALUES (?, 'A local title')", ("notes:" + NOTE_A,))
    con.commit()
    con.close()
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(db))
    world.add("W1", state="done")
    world.digest("W1", (NOTE_A, "ann"), (NOTE_B, "mali"))
    world.build()
    capsys.readouterr()
    assert fj.main(["--pending", "--json"]) == 0
    (row,) = json.loads(capsys.readouterr().out)
    assert (row["key"], row["note"], row["author"]) == ("W1", NOTE_A, "ann")
    assert row["note_title"] == "A local title" and row["abstract"]
    assert fj.main(["--set", "W1", NOTE_A, "same", "--reason", "same bound"]) == 0
    capsys.readouterr()
    assert fj.main(["--pending"]) == 0
    assert capsys.readouterr().out.startswith("0 pair(s)")
    for bad in (["W1", NOTE_A, "maybe"], ["W9", NOTE_A, "same"]):
        with pytest.raises(SystemExit):
            fj.main(["--set", *bad, "--reason", "x"])
    world.build()
    assert f"W1/{NOTE_A}" in world.links()
    assert "A local title" not in world.out.read_text()


def test_arxiv_ancillary_lean_is_a_formal_attached_entry(world: World) -> None:
    """#558: Lean beyond Zenodo: arXiv ancillary files (lean_attached.json, same shape) reach formal_attached."""
    world.add("W9", ids={"arxiv": "2601.00001"})
    store = {
        "arxiv:2601.00001": {
            "checked": "2026-12-22",
            "files": ["Cycles.lean"],
            "decls": {},
            "source": "arxiv",
            "link": "https://arxiv.org/abs/2601.00001",
        }
    }
    (world.c / "lean_attached.json").write_text(json.dumps(store))
    world.build()
    e = world.entries()[af.TAG + "formal_attached/arxiv:2601.00001"]
    assert "Cycles.lean" in (e.findtext(A + "summary") or "")
