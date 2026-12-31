"""./p corpus refresh (staged steps with fake runners, no network) and triage (principia/corpus_refresh.py, #284)."""
import datetime
import pathlib
import json
import os

import pytest

from principia import corpus_refresh as cr
from principia import fileio, unified


def rec(key, **kw):
    return {**dict(key=key, citation=f"A ({kw.pop('year', 2026)}) Title {key}", year=2026, ids={}, hop=4, abstract="First line.\nSecond.",
                   access="abstract-only:no-oa-link", statements=[]), **kw}


@pytest.fixture(autouse=True)
def no_network(monkeypatch):
    """The soft lts_watch step synced Left to Solve over the real network in these tests (~50 s each)."""
    from principia import lts_watch

    def fetch(*a, **kw):
        raise OSError("no network in tests")

    monkeypatch.setattr(lts_watch, "fetch", fetch)


@pytest.fixture
def root(tmp_path):
    c = tmp_path / "work" / "corpus"
    c.mkdir(parents=True)
    (c / "snow.json").write_text(json.dumps({"nodes": {"W1": {"hop": 0}}, "edges": [], "done": []}))
    (c / "INDEX.jsonl").write_text(json.dumps(rec("W1", extra_old=1)) + "\n")
    (c / "graph.tsv").write_text("from\tto\trelation\n")
    (c / "fresh_state.json").write_text(json.dumps({"last_ok": "2026-12-15", "last_run": "2026-12-16"}))
    (c / "added.tsv").write_text("")
    (c / "papers.tsv").write_text("old\n")
    return tmp_path


def fake(fail=None, calls=None):
    def run(cmd, cwd, timeout=0):
        cwd = str(cwd)
        name = os.path.basename(cmd[2] if cmd[0] != "x" and len(cmd) > 2 and str(cmd[2]).endswith(".py") else cmd[0])
        if calls is not None:
            calls.append(name)
        if fail == name:
            return 3, "boom"
        cor = os.path.join(cwd, "work", "corpus")
        if name == "fresh.py":
            pathlib.Path(cmd[3]).write_text(json.dumps({}))
            sel = cmd[cmd.index("--sources") + 1] if "--sources" in cmd else "all"
            return 0, f"zbmath   ok       1 new hits in 5 calls\ns2       skipped  0 new hits in 0 calls (no s2 key configured)\nsources={sel}\n2 fresh candidates since 2026-12-12 (all sources ok)"
        if name == "merge_fresh.py":
            st = json.loads(pathlib.Path(os.path.join(cor, "snow.json")).read_text())
            st["nodes"]["W2"] = {"hop": 4}
            pathlib.Path(os.path.join(cor, "snow.json")).write_text(json.dumps(st))
            return 0, ""
        if name == "build_index.py":
            with open(os.path.join(cor, "INDEX.jsonl"), "w") as f:
                for k in ("W1", "W2"):
                    f.write(json.dumps(rec(k, rebuilt=True)) + "\n")
            pathlib.Path(os.path.join(cor, "graph.tsv")).write_text("from\tto\trelation\nW1\tW2\tcites\n")
            return 0, ""
        if name == "build_public.py":
            pathlib.Path(os.path.join(cor, "papers.tsv")).write_text("new\n")
            return 0, "papers.tsv written"
        if name == "new_digest.py":
            pathlib.Path(os.path.join(cor, "NEW.md")).write_text("digest\n")
        return 0, ""
    return run


def test_refresh_logs_per_source_lines_and_passes_sources(root, tmp_path):
    seen = []
    base = fake()
    s = cr.refresh(root, today="2026-12-17", run=lambda cmd, cwd, timeout=0: (seen.append(list(cmd)), base(cmd, cwd, timeout))[1],
                   free_gb=lambda: 50, tmp_base=str(tmp_path), sources="zbmath,s2")
    assert [x.split()[0] for x in s["fresh_sources"]] == ["zbmath", "s2"]
    assert any("--sources" in c and "zbmath,s2" in c for c in seen)


def test_refresh_success_marks_new_untriaged_and_keeps_old(root, tmp_path):
    calls = []
    s = cr.refresh(root, today="2026-12-17", run=fake(calls=calls), free_gb=lambda: 50, tmp_base=str(tmp_path))
    assert not s["failed"] and s["stats"]["new_papers"] == 1 and s["stats"]["new_edges"] == 1
    lines = [json.loads(x) for x in (root / "work/corpus/INDEX.jsonl").read_text().splitlines()]
    assert [r["key"] for r in lines] == ["W1", "W2"]
    assert lines[0].get("extra_old") == 1 and "rebuilt" not in lines[0] and lines[1]["rebuilt"]  # old kept verbatim
    t = json.loads((root / "work/corpus/triage.json").read_text())
    assert t == {"W2": {"state": "untriaged", "first_seen": "2026-12-17"}}
    assert (root / "work/corpus/papers.tsv").read_text() == "new\n"
    assert (root / "log/corpus_refresh/2026-12-17.json").is_file()
    assert calls.index("fresh.py") < calls.index("merge_fresh.py") < calls.index("snow.py") < calls.index("build_index.py")
    assert "hop3" not in " ".join(calls) and "--since" not in calls
    assert not list(tmp_path.glob("corpus-refresh-*"))  # stage removed


def test_failed_merge_stops_dependents_and_installs_only_fresh_files(root, tmp_path, capsys):
    calls = []
    s = cr.refresh(root, today="2026-12-17", run=fake(fail="merge_fresh.py", calls=calls), free_gb=lambda: 50, tmp_base=str(tmp_path))
    assert s["failed"] == ["merge"]
    assert "build_index.py" not in calls and "snow.py" not in calls
    assert s["steps"]["index"]["status"] == "skipped"
    assert (root / "work/corpus/INDEX.jsonl").read_text().count("\n") == 1
    assert not (root / "work/corpus/triage.json").exists()
    assert "[merge] FAILED" in capsys.readouterr().out


def test_failed_public_installs_neither_index_nor_papers(root, tmp_path):
    s = cr.refresh(root, today="2026-12-17", run=fake(fail="build_public.py"), free_gb=lambda: 50, tmp_base=str(tmp_path))
    assert s["failed"] == ["public"]
    assert (root / "work/corpus/INDEX.jsonl").read_text().count("\n") == 1
    assert (root / "work/corpus/papers.tsv").read_text() == "old\n"


def test_disk_guard_and_dry_run_write_nothing(root, tmp_path, capsys):
    s = cr.refresh(root, today="2026-12-17", run=fake(), free_gb=lambda: 0.5, tmp_base=str(tmp_path))
    assert s["refused"] == "disk" and not (root / "log").exists()
    calls = []
    s = cr.refresh(root, today="2026-12-17", dry_run=True, run=fake(calls=calls), free_gb=lambda: 50, tmp_base=str(tmp_path))
    out = capsys.readouterr().out
    assert "since 2026-12-12" in out and "step 1" in out
    assert calls == ["snow.py"]  # only the local hop3 --dry-run listing
    assert not (root / "log").exists() and not list(tmp_path.glob("corpus-refresh-*"))


def test_triage_list_and_mark(root, monkeypatch, capsys):
    monkeypatch.setenv("PRINCIPIA_CORPUS_INDEX", str(root / "work/corpus/INDEX.jsonl"))
    (root / "work/corpus/INDEX.jsonl").write_text("".join(json.dumps(rec(k, ids={"doi": "10.5281/zenodo.1"})) + "\n" for k in ("W1", "W2")))
    cr.save_triage({"W1": {"state": "untriaged", "first_seen": "2026-12-16"}, "W2": {"state": "done"}})
    assert cr.triage_main(["--list", "--json"]) == 0
    rows = json.loads(capsys.readouterr().out)
    assert [r["id"] for r in rows] == ["W1"] and rows[0]["source"] == "zenodo" and rows[0]["abstract"] == "First line."
    assert cr.triage_main(["--mark", "corpus:W1", "nope", "--as", "offtopic", "--note", "chem"]) == 0
    assert "unknown ids: nope" in capsys.readouterr().out
    t = cr.load_triage()
    assert t["W1"]["state"] == "offtopic" and t["W1"]["note"] == "chem"
    assert cr.list_untriaged() == []


def test_unified_signal_penalty_and_flags():
    base = {"tier": "C", "pagerank_norm": 0.0}
    q0 = unified.quality({"kind": "work"}, dict(base))
    assert unified.quality({"kind": "work"}, dict(base, triage="untriaged")) == pytest.approx(q0 - unified.TRIAGE_PENALTY, abs=1e-4)
    assert "triaged off-topic" in unified.red_flags({"kind": "work"}, {"triage": "offtopic"})
    assert unified.red_flags({"kind": "work"}, {"triage": "untriaged"}) == []  # neutral: a tag, not a red flag
    h = {"kind": "work", "subkind": "paper", "title": "T", "id": "corpus:W9", "source": "corpus", "signals": {"triage": "untriaged"}}
    assert "untriaged" in unified.fmt_hit(h)


def test_refresh_runs_history_and_prior_digest_steps_without_an_index(root, tmp_path):
    """The new nightly steps run after the unified build and never touch the shared index or network from a temp root."""
    s = cr.refresh(root, today="2026-12-17", run=fake(), free_gb=lambda: 50, tmp_base=str(tmp_path))
    assert s["steps"]["history"]["status"] == "warn" and "no index" in s["steps"]["history"]["line"]  # soft failure
    assert s["steps"]["prior_digest"]["status"] == "ok" and "skipped" in s["steps"]["prior_digest"]["line"]
    assert not s["failed"]
    assert s["steps"]["rediscovery"]["status"] == "ok" and "skipped" in s["steps"]["rediscovery"]["line"]


def test_partial_refresh_starts_from_the_named_sources(root):
    state = {"last_ok": "2026-12-01", "sources": {"hal": {"last_ok": "2026-12-15"}}}
    (root / "work/corpus/fresh_state.json").write_text(json.dumps(state))
    seen = []
    base = fake()
    cr.refresh(root, today="2026-12-17", sources="hal", free_gb=lambda: 50, tmp_base=str(root),
               run=lambda cmd, cwd, timeout=0: (seen.append(list(cmd)), base(cmd, cwd, timeout))[1])
    fresh_cmd = next(c for c in seen if str(c[2]).endswith("fresh.py"))
    assert fresh_cmd[fresh_cmd.index("--since") + 1] == "2026-12-12"


def light(root, tmp_path, calls, run=None, **kw):
    base = run or fake()
    return cr.refresh(root, run=lambda cmd, cwd, timeout=0: (calls.append([str(x) for x in cmd]), base(cmd, cwd, timeout))[1],
                      free_gb=lambda: 50, tmp_base=str(tmp_path), light=True, now=datetime.datetime(2026, 12, 17, 8, 5),
                      **{"today": "2026-12-17", **kw})


def test_light_run_is_local_keeps_the_nightly_windows_and_logs_by_run(root, tmp_path):
    calls: list[list[str]] = []
    state = (root / "work/corpus/fresh_state.json").read_text()

    def run(cmd, cwd, timeout=0):
        if str(cmd[2]).endswith("fresh.py"):  # fresh.py moves its (staged) state file
            (pathlib.Path(cwd) / "work/corpus/fresh_state.json").write_text('{"last_ok": "2026-12-17"}')
        return fake()(cmd, cwd, timeout)

    s = light(root, tmp_path, calls, run)
    assert not s["failed"] and s["stats"]["new_papers"] == 1
    assert (root / "work/corpus/fresh_state.json").read_text() == state  # the nightly searches from the same date
    assert (root / "log/corpus_refresh/2026-12-17-light-0805.json").is_file()
    assert not (root / "log/corpus_refresh/2026-12-17.json").exists()
    flat = [" ".join(c) for c in calls]
    assert any("--sources " + cr.LIGHT_SOURCES in c for c in flat)
    assert any("snow.py" in c and "hop3" in c for c in flat)  # the light run hops too (user 24 Dec: cheap, finds things fast)
    assert not any(w in c for c in flat for w in ("export", "publish", "lit parts", "lit missing", "id_aliases"))
    assert set(s["steps"]) >= {"fetch", "ingest", "index", "fts", "unified", "prior_digest", "zenodo_lean", "ledger"}
    assert not set(s["steps"]) & {"history", "tagged", "lts_watch", "parts"}


@pytest.mark.parametrize("is_light", [True, False])
def test_every_run_refreshes_the_ledger_file_list(root, tmp_path, is_light):  # #551
    calls: list[list[str]] = []
    cr.refresh(root, today="2026-12-17", free_gb=lambda: 50, tmp_base=str(tmp_path), light=is_light,
               run=lambda cmd, cwd, timeout=0: (calls.append([str(x) for x in cmd]), fake()(cmd, cwd, timeout))[1])
    assert any(c[1:] == ["lean", "index", "--refresh"] for c in calls)


def test_ledger_list_refreshes_even_when_the_corpus_step_fails_and_a_stale_list_is_a_warning(root, tmp_path):
    def run(cmd, cwd, timeout=0):
        if cmd[1] == "lean":
            return 0, "lean: index refresh failed (timeout); using the cached list\nlean index: 9 files"
        return fake(fail="merge_fresh.py")(cmd, cwd, timeout)

    s = cr.refresh(root, today="2026-12-17", run=run, free_gb=lambda: 50, tmp_base=str(tmp_path))
    assert s["steps"]["ledger"]["status"] == "warn" and s["failed"] == ["merge"]


def test_zenodo_lean_step_looks_up_new_records_only(root, tmp_path):
    def run(cmd, cwd, timeout=0):
        rc, out = fake()(cmd, cwd, timeout)
        if str(cmd[2]).endswith("build_index.py"):
            with open(pathlib.Path(cwd) / "work/corpus/INDEX.jsonl", "w") as f:
                for k, n in (("W1", "10001"), ("W2", "10002")):
                    f.write(json.dumps(rec(k, ids={"doi": f"10.5281/zenodo.{n}"})) + "\n")
        return rc, out

    asked: list[str] = []
    s = cr.refresh(root, today="2026-12-17", run=run, free_gb=lambda: 50, tmp_base=str(tmp_path),
                   zenodo_get=lambda u: asked.append(u) or {"files": []})
    assert asked == ["https://zenodo.org/api/records/10002"]
    assert s["steps"]["zenodo_lean"]["status"] == "ok"
    assert "10002" in json.loads((root / "work/corpus/zenodo_lean.json").read_text())


def test_one_refresh_at_a_time(root, tmp_path, capsys):
    calls: list[list[str]] = []
    with fileio.locked(cr.lock_path(root)):
        s = light(root, tmp_path, calls)
        assert s["skipped"] == "locked" and not calls
        s = cr.refresh(root, today="2026-12-17", run=fake(), free_gb=lambda: 50, tmp_base=str(tmp_path), lock_wait=0.1)
        assert s["refused"] == "locked"
    assert "another corpus refresh" in capsys.readouterr().out
    assert not light(root, tmp_path, calls).get("skipped") and calls  # released


def test_slow_steps_compare_with_the_last_seven_runs_of_the_same_kind(tmp_path):  # #553
    def log(name, **secs):
        (tmp_path / f"{name}.json").write_text(json.dumps({"steps": {k: {"seconds": v} for k, v in secs.items()}}))

    for d in range(10, 17):
        log(f"2026-12-{d}", unified=30, fetch=100)
    log("2026-12-09", unified=500, fetch=100)  # older than the last seven: ignored
    log("2026-12-16-seed", unified=500)
    log("2026-12-16-light-0100", unified=500)
    log("2026-12-17", unified=999)  # the run being (re)written
    steps = {"unified": {"seconds": 61.0}, "fetch": {"seconds": 190.0}, "new": {"seconds": 99.0}, "x": {"status": "skipped"}}
    out = cr.slow_steps(tmp_path, steps, light=False, run_id="2026-12-17")
    assert out == ["slow: unified 61 s (median of last 7 runs 30 s)"]
    assert cr.slow_steps(tmp_path, {"unified": {"seconds": 29.0}}, False, "2026-12-17") == []  # under 30 s
    assert cr.slow_steps(tmp_path, {"unified": {"seconds": 600.0}}, True, "2026-12-17-light-0900") == []  # 600 < 2 x 500


def test_refresh_summary_carries_the_slow_line(root, tmp_path, monkeypatch):  # #553
    monkeypatch.setattr(cr, "slow_steps", lambda *a, **k: ["slow: unified 61 s (median of last 7 runs 30 s)"])
    s = cr.refresh(root, today="2026-12-17", run=fake(), tmp_base=str(tmp_path), free_gb=lambda: 5.0)
    assert s["slow"] and s["summary"].endswith("slow: unified 61 s (median of last 7 runs 30 s)")


def test_no_index_defers_the_index_readers_to_after_index(root, tmp_path, capsys):
    """31 Dec: the chores index step built the index a second time. `--no-index` leaves it (and what reads it) to the
    caller; `--after-index` then runs those steps with the run's new keys."""
    calls: list[list[str]] = []
    s = cr.refresh(root, today="2026-12-17", free_gb=lambda: 50, tmp_base=str(tmp_path), no_index=True,
                   run=lambda cmd, cwd, timeout=0: (calls.append([str(x) for x in cmd]), fake()(cmd, cwd, timeout))[1])
    assert not s["failed"]
    assert not any("index" in c and "--build" in c for c in calls)
    assert not set(s["steps"]) & {"unified", "history", "prior_digest", "feed"}
    pending = json.loads(cr.deferred_path(root).read_text())
    assert pending["date"] == "2026-12-17" and len(pending["new_keys"]) == 1
    cr.defer_after_index(root, "2026-12-18", ["another"], False)  # a second run before the index was built
    assert json.loads(cr.deferred_path(root).read_text())["new_keys"] == [*pending["new_keys"], "another"]
    capsys.readouterr()
    assert cr.after_index(root) == 0
    out = capsys.readouterr().out
    assert all(f"[{n}]" in out for n in ("history", "prior_digest", "rediscovery", "lts_watch", "tagged", "feed"))
    assert not cr.deferred_path(root).exists()
    assert cr.after_index(root) == 0 and "nothing deferred" in capsys.readouterr().out
