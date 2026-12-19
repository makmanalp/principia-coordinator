"""`principia lit all` fan-out: fair selection, skipped reasons, GitHub sources and their shared budget, deadlines (fixtures, no network)."""
import io
import json
import shutil
import subprocess
import urllib.error

import pytest
from principia import lit
from lit_common import (ARXIV, CROSSREF, FakeGh, HEX, LTS, RST, SE, ZB, _exc, net)  # noqa: F401


# ---------------------------------------------------------------- fair merge: floor, hidden line, rotation

def _hits(src, k):
    return [{"source": src, "title": f"{src} paper number {i} about collatz descent", "id": f"{src}{i}",
             "url": f"https://x/{src}/{i}"} for i in range(k)]


def test_fair_select_floor_hidden_and_rotation():
    groups = {s: _hits(s, 4) for s in "abcdefghij"}  # 10 sources: round 1 alone exceeds n=8
    rows, hidden = lit.fair_select(groups, 8, "collatz")
    assert [h["source"] for h in rows] == list("abcdefghij")  # every source's rank-1 hit, all 10 shown
    assert all(h["id"].endswith("0") for h in rows)
    assert hidden == {s: 3 for s in "abcdefghij"}
    rows, hidden = lit.fair_select(groups, 13, "collatz")  # 3 extra rows, from the rotated order
    assert len(rows) == 13 and sum(hidden.values()) == 40 - 13
    extra = [h["source"] for h in rows[10:]]
    assert extra == lit.rotate_for(list("abcdefghij"), "collatz")[:3]
    # rotation is deterministic and depends on the query
    assert lit.rotate_for(list("abcdefghij"), "collatz") == lit.rotate_for(list("abcdefghij"), "COLLATZ")
    assert len({tuple(lit.rotate_for(list("abcdefghij"), q)) for q in ("x", "y", "z", "descent", "tao")}) > 1
    # a source with nothing contributes nothing and is not hidden
    rows, hidden = lit.fair_select({"a": _hits("a", 1), "b": []}, 5, "q")
    assert len(rows) == 1 and hidden == {}


def test_all_prints_floor_more_line_json_and_logs(net, monkeypatch, tmp_path, capsys):
    srcs = ["arxiv", "zbmath", "mo", "crossref", "reservoir", "pa"]
    monkeypatch.setattr(lit, "search", lambda s, q, n, o, r: _hits(s, 4))
    monkeypatch.setattr(lit, "cache_search", lambda q, n: [])
    monkeypatch.setattr(lit.paths, "LOG", tmp_path)
    assert lit.main(["all", "collatz", "descent", "--n", "3", "--sources", ",".join(srcs)]) == 0
    out = capsys.readouterr().out.splitlines()
    assert [l.split("]")[0] for l in out if l.startswith("[")] == ["[" + s for s in srcs]  # all six, n=3 notwithstanding
    more = [l for l in out if l.startswith("more:")]
    assert len(more) == 1 and "arxiv +3" in more[0] and "pa +3" in more[0] and "--n N" in more[0]
    assert lit.main(["all", "collatz", "descent", "--n", "8", "--json", "--sources", ",".join(srcs)]) == 0
    j = json.loads(capsys.readouterr().out)
    assert len(j["hits"]) == 8 and sum(j["hidden"]["remote"].values()) == 24 - 8
    rows = [json.loads(l) for l in (tmp_path / "lit_queries.jsonl").read_text().splitlines()]
    assert len(rows) == 2 and rows[1]["shown"]["arxiv"] >= 1 and sum(rows[1]["hidden"].values()) == 16
    line = lit.shown_hidden_summary("nobody", tmp_path / "lit_queries.jsonl")
    assert "2 queries" in line and "arxiv " in line


def test_all_local_round_robin_across_corpora(net, monkeypatch, capsys):
    def local(q, n, no_notes=False, offline=False):
        return [dict(lit.hit("LOCAL", f"{c} {i}", id=f"{c}{i}"), corpus=c)
                for c in ("work", "work", "work", "work", "notes", "fc") for i in [0]] + \
               [dict(lit.hit("LOCAL", f"work extra {i}", id=f"w{i}"), corpus="work") for i in range(3)]
    monkeypatch.setattr(lit, "local_search", local)
    monkeypatch.setattr(lit, "cache_search", lambda q, n: [])
    assert lit.main(["all", "collatz", "--local-only"]) == 0
    out = capsys.readouterr().out.splitlines()
    ids = [l.split("| ")[0] for l in out if l.startswith("[LOCAL]")]  # noqa: F841
    assert any("notes0" in l for l in out) and any("fc0" in l for l in out)  # notes and fc not crowded out by work
    assert any(l.startswith("more (local): work +") for l in out)


def test_hex_filters_and_labels_provenance(net, capsys):
    n = net({"hexagonmath.org/api/v1/works": HEX})
    h = lit.search("hex", "Collatz cycle", 5)
    assert [x["title"] for x in h] == ["Effective Pade Measures"]
    assert "q=collatz" in n.calls[0][0]
    assert h[0]["url"] == "https://hexagonmath.org/2612.01142" and h[0]["year"] == 2026
    assert "authorship=mixed" in h[0]["provenance"] and "unrefereed" not in h[0]["label"] and "no peer review" in h[0]["label"]
    assert lit.main(["hex", "collatz"]) == 0
    assert "[hex] 2026 Sadeghi:" in capsys.readouterr().out


def test_rst_get_only_and_problem_param(net, capsys):
    n = net({"rstation.ai/api/v1/search": RST})
    h = lit.search("rst", "collatz", 5, {"problem": "collatz"})
    assert "problem_name=collatz" in n.calls[0][0] and n.calls[0][2] is None  # GET, no body
    assert h[0]["url"] == "https://rstation.ai/papers/collatz_346" and "unrefereed" in h[0]["label"]
    assert h[1]["title"].startswith("comments c9")
    assert lit.main(["rst", "collatz", "--problem", "collatz"]) == 0
    assert "[rst] 2026 papers: Sharp thresholds" in capsys.readouterr().out


def test_rst_needs_auth_is_unavailable(net, capsys):
    net({"rstation.ai": urllib.error.HTTPError("u", 401, "Unauthorized", {}, io.BytesIO(b""))})
    assert lit.main(["rst", "collatz"]) == 1
    assert "needs authentication" in capsys.readouterr().err


def test_gh_search_command_cache_and_scope(net, monkeypatch, capsys):
    g = FakeGh()
    monkeypatch.setattr(lit, "GH_RUN", g)
    h = lit.search("gh", "Collatz", 5, {"repo": "google-deepmind/formal-conjectures", "ext": "lean"})
    cmd = [c for c in g.calls if c[1] == "search"][0]
    assert cmd[:4] == ["gh", "search", "code", "Collatz"] and "--repo" in cmd and "--extension" in cmd
    assert h[0]["id"].endswith(":FormalConjectures/Wikipedia/CollatzConjecture.lean") and "Collatz conjecture" in h[0]["snippet"]
    lit.search("gh", "Collatz", 5, {"repo": "google-deepmind/formal-conjectures", "ext": "lean"})
    assert len([c for c in g.calls if c[1] == "search"]) == 1  # second call came from the cache
    assert lit.main(["gh", "Collatz"]) == 1 and "--repo" in capsys.readouterr().err  # unscoped refused


def test_gh_rate_limit_spent_does_not_search(net, monkeypatch, capsys):
    g = FakeGh(remaining=0)
    monkeypatch.setattr(lit, "GH_RUN", g)
    assert lit.main(["gh", "x", "--owner", "o"]) == 1
    assert "rate limit spent" in capsys.readouterr().err and not [c for c in g.calls if c[1] == "search"]


def test_tc_is_gh_owner_lean_and_labelled(net, monkeypatch):
    g = FakeGh()
    monkeypatch.setattr(lit, "GH_RUN", g)
    h = lit.search("tc", "Collatz", 3)
    cmd = [c for c in g.calls if c[1] == "search"][0]
    assert cmd[cmd.index("--owner") + 1] == "TauCetiProject" and cmd[cmd.index("--extension") + 1] == "lean"
    assert h[0]["source"] == "tc" and "human-reviewed" in h[0]["label"]


def test_fc_oam_fall_back_to_gh_without_clone(net, monkeypatch, tmp_path, capsys):
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path / "none"))
    g = FakeGh()
    monkeypatch.setattr(lit, "GH_RUN", g)
    assert lit.main(["fc", "collatz"]) == 0
    cap = capsys.readouterr()
    assert "falling back to GitHub code search on google-deepmind/formal-conjectures" in cap.err
    assert cap.out.startswith("[gh]") or "[fc]" in cap.out
    lit.search("oam", "collatz", 3)
    assert any(c[c.index("--repo") + 1] == "openai/math" for c in g.calls if "--repo" in c)


def test_all_default_includes_new_sources(net, monkeypatch, tmp_path, capsys):
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path / "none"))
    monkeypatch.setattr(lit, "local_search", lambda *a, **k: [])
    monkeypatch.setattr(lit, "cache_search", lambda *a, **k: [])
    monkeypatch.setattr(lit, "reservoir_index", lambda load=True: None)
    monkeypatch.setattr(lit, "pa_index", lambda load=True: None)
    g = FakeGh()
    monkeypatch.setattr(lit, "GH_RUN", g)
    net({"hexagonmath.org": HEX, "rstation.ai": RST, "arxiv": ARXIV, "zbmath": ZB, "stackexchange": SE,
         "crossref": CROSSREF})
    assert lit.main(["all", "Collatz", "--json"]) == 0
    out = json.loads(capsys.readouterr().out)
    srcs = {s for h in out["hits"] for s in h["source"].split("+")}
    assert {"hex", "rst", "tc"} <= srcs, out["notes"]
    assert "hex" in lit.ready("hex") or "Hexagon" in lit.ready("hex")


# ---------------------------------------------------------------- skipped-source reasons

def _skipped_all(monkeypatch, capsys, srcs, *extra):
    monkeypatch.setattr(lit, "local_search", lambda *a, **k: [])
    monkeypatch.setattr(lit, "cache_search", lambda *a, **k: [])
    assert lit.main(["all", "collatz", "--refresh", "--json", "--sources", ",".join(srcs), *extra]) == 0
    return json.loads(capsys.readouterr().out)["skipped"]


def _gh_returning(rc, err):
    def g(*a, **k):
        return subprocess.CompletedProcess(a[0], rc, "", err)
    return g


def test_classify_gh_missing_auth_ratelimit(net, monkeypatch, tmp_path):
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path / "none"))
    sk = {e["source"]: e for e in
          [lit.skipped_entry("tc", _exc(lambda: lit.search("tc", "x", 2)))]}
    assert sk["tc"]["code"] == "no-gh" and sk["tc"]["text"] == "gh not installed"  # FileNotFoundError from net fixture
    monkeypatch.setattr(lit, "GH_RUN", _gh_returning(4, "To get started with GitHub CLI, please run: gh auth login"))
    assert lit.skipped_entry("tc", _exc(lambda: lit.search("tc", "y", 2)))["code"] == "gh-auth"
    monkeypatch.setattr(lit, "GH_RUN", _gh_returning(1, "HTTP 401: Bad credentials"))
    assert lit.skipped_entry("tc", _exc(lambda: lit.search("tc", "z", 2)))["code"] == "gh-auth"
    monkeypatch.setattr(lit, "GH_RUN", _gh_returning(1, "gh: API rate limit exceeded (HTTP 403)"))
    assert lit.skipped_entry("tc", _exc(lambda: lit.search("tc", "w", 2)))["code"] == "rate-limited"


def test_fc_oam_missing_clone_and_keyless_s2(net, monkeypatch, tmp_path, capsys):
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path / "none"))
    monkeypatch.setattr(lit, "GH_RUN", _gh_returning(4, "gh auth login required"))
    sk = _skipped_all(monkeypatch, capsys, ["fc", "oam", "s2", "tc"])
    by = {e["source"]: e for e in sk}
    assert by["fc"]["code"] == "gh-auth" and by["fc"]["text"] == "no clone; gh fallback failed: gh not logged in"
    assert by["s2"] == {"source": "s2", "code": "no-key", "text": "no key"}
    assert by["tc"]["code"] == "gh-auth"
    line = lit.skipped_line(sk)
    assert "fc, oam (no clone; gh fallback failed: gh not logged in)" in line and "s2 (no key)" in line


def test_random_runtime_error_becomes_other(net, monkeypatch, capsys):
    def boom(q, n, o):
        raise RuntimeError("kaboom " + "x" * 100)
    monkeypatch.setitem(lit.SOURCES, "arxiv", boom)
    monkeypatch.setitem(lit.SOURCES, "zbmath", lambda q, n, o: [lit.hit("zbmath", "A paper", id="z1")])
    sk = _skipped_all(monkeypatch, capsys, ["arxiv", "zbmath"])
    assert len(sk) == 1 and sk[0]["source"] == "arxiv" and sk[0]["code"] == "other"
    assert sk[0]["text"].startswith("kaboom xxx") and len(sk[0]["text"]) <= 60


def test_network_and_ratelimit_codes_in_fanout(net, monkeypatch, capsys):
    def a(q, n, o):
        raise urllib.error.URLError("dns")

    def b(q, n, o):
        raise urllib.error.HTTPError("u", 429, "Too Many", {}, io.BytesIO(b""))
    monkeypatch.setitem(lit.SOURCES, "arxiv", a)
    monkeypatch.setitem(lit.SOURCES, "zbmath", b)
    sk = _skipped_all(monkeypatch, capsys, ["arxiv", "zbmath"])
    assert {e["source"]: e["code"] for e in sk} == {"arxiv": "network", "zbmath": "rate-limited"}
    assert [e["text"] for e in sk if e["source"] == "zbmath"] == ["rate-limited: retry with --slow"]


def test_skipped_line_grouping_and_empty():
    es = [{"source": s, "code": c, "text": t} for s, c, t in
          [("s2", "no-key", "no key"), ("exa", "no-key", "no key"), ("tc", "no-gh", "gh not installed"),
           ("gh", "no-gh", "gh not installed"), ("rst", "auth-required", "auth required")]]
    assert lit.skipped_line(es) == ("skipped: tc, gh (gh not installed) · s2, exa (no key) · rst (auth required)")
    assert lit.skipped_line([]) == ""


def test_text_output_and_empty_case(net, monkeypatch, capsys):
    monkeypatch.setattr(lit, "local_search", lambda *a, **k: [])
    monkeypatch.setattr(lit, "cache_search", lambda *a, **k: [])
    monkeypatch.setitem(lit.SOURCES, "arxiv", lambda q, n, o: [lit.hit("arxiv", "P", id="a1")])
    assert lit.main(["all", "collatz", "--sources", "arxiv", "--refresh"]) == 0
    out = capsys.readouterr().out
    assert "skipped" not in out
    monkeypatch.setitem(lit.SOURCES, "zbmath", lambda q, n, o: (_ for _ in ()).throw(RuntimeError("bad")))
    assert lit.main(["all", "collatz", "--sources", "arxiv,zbmath", "--refresh"]) == 0
    out = capsys.readouterr().out.splitlines()
    assert "skipped: zbmath (bad)" in out and any(l.startswith("scanned:") and "arxiv 1" in l for l in out)
    assert not any("zbmath" in l for l in out if l.startswith("not scanned:"))  # already on the skipped line
    assert lit.main(["all", "collatz", "--sources", "arxiv", "--refresh", "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["skipped"] == []


def test_default_all_reports_unused_keyed_and_uncached(net, monkeypatch, capsys, tmp_path):
    monkeypatch.setattr(lit, "local_search", lambda *a, **k: [])
    monkeypatch.setattr(lit, "cache_search", lambda *a, **k: [])
    for s in list(lit.SOURCES):
        monkeypatch.setitem(lit.SOURCES, s, lambda q, n, o: [])
    assert lit.main(["all", "collatz", "--refresh", "--json"]) == 0
    sk = {e["source"]: e for e in json.loads(capsys.readouterr().out)["skipped"]}
    assert sk["s2"]["code"] == "no-key" and sk["exa"]["code"] == "no-key"
    assert sk["reservoir"]["code"] == "not-cached" and "lit reservoir" in sk["reservoir"]["text"]


def test_single_source_reason_on_stderr_and_sources_vocabulary(net, monkeypatch, capsys):
    assert lit.main(["tc", "collatz"]) == 1
    cap = capsys.readouterr()
    assert cap.out == "" and "skipped: tc (gh not installed)" in cap.err
    monkeypatch.setattr(lit.shutil, "which", lambda c: None)
    assert lit.not_ready("tc") == ("no-gh", "gh not installed")
    assert lit.main(["sources"]) == 0
    out = capsys.readouterr().out
    assert any(l.startswith("s2") and "[no-key: no key]" in l for l in out.splitlines())


# ---- ghrepo and the shared GitHub budget

REPOS = {"items": [
    {"full_name": "o/collatz-lean", "description": "Lean 4 proofs about 3x+1", "stargazers_count": 42,
     "updated_at": "2026-12-01T10:00:00Z", "license": {"spdx_id": "MIT"}, "topics": ["lean4", "collatz"],
     "html_url": "https://github.com/o/collatz-lean"},
    {"full_name": "o/bare", "description": None, "stargazers_count": 1, "updated_at": "2026-11-01T00:00:00Z",
     "license": None, "topics": [], "html_url": "https://github.com/o/bare"}]}


class RepoGh(FakeGh):
    def __call__(self, argv, **kw):
        import subprocess as sp
        if argv[1:2] == ["api"] and "search/repositories" in argv:
            self.calls.append(argv)
            return sp.CompletedProcess(argv, 0, json.dumps(REPOS), "")
        return super().__call__(argv, **kw)


def _search_calls(g):
    return [c for c in g.calls if c[1] == "search" or (c[1] == "api" and "search/repositories" in c)]


def test_ghrepo_args_and_house_format(net, monkeypatch, capsys):
    g = RepoGh()
    monkeypatch.setattr(lit, "GH_RUN", g)
    assert lit.main(["ghrepo", "collatz", "--owner", "o", "--topic", "lean4", "--lang", "lean",
                     "--sort", "stars", "--n", "5"]) == 0
    cmd = _search_calls(g)[0]
    q = cmd[cmd.index("-f") + 1]
    assert q == "q=collatz user:o topic:lean4 language:lean" and "sort=stars" in cmd and "per_page=5" in cmd
    out = capsys.readouterr().out.splitlines()
    assert out[0].startswith("[ghrepo] o/collatz-lean  ★42  2026-12-01  MIT  [lean4, collatz]")
    assert "Lean 4 proofs" in out[0] and out[0].endswith("https://github.com/o/collatz-lean")
    assert "NO LICENSE" in out[1] and "o/bare" in out[1]


def test_ghrepo_rejects_odd_qualifiers_and_sort(net, monkeypatch):
    monkeypatch.setattr(lit, "GH_RUN", RepoGh())
    with pytest.raises(lit.Unavailable):
        lit.search("ghrepo", "x", 3, {"owner": "o stars:>1"})
    with pytest.raises(lit.Unavailable):
        lit.search("ghrepo", "x", 3, {"sort": "cited"})


def test_ghrepo_in_sources_and_not_ready_checks_auth(net, monkeypatch):
    assert "ghrepo" in lit.SOURCES and "keyless" in lit.ready("ghrepo")
    monkeypatch.setattr(lit, "GH_RUN", RepoGh())
    assert lit.not_ready("ghrepo") is None
    monkeypatch.setattr(lit, "GH_RUN", _gh_returning(1, "You are not logged into any GitHub hosts"))
    assert lit.not_ready("ghrepo") == ("gh-auth", "gh not logged in")


def test_gh_bucket_classification():
    assert lit.gh_bucket(["search", "code", "x"]) == "code_search"
    assert lit.gh_bucket(["search", "repos", "x"]) == "search"
    assert lit.gh_bucket(["api", "-X", "GET", "search/repositories"]) == "search"
    assert lit.gh_bucket(["api", "rate_limit"]) is None
    assert lit.gh_bucket(["api", "repos/o/r"]) == "core"


def test_budget_is_shared_across_sources_and_persisted(net, monkeypatch):
    g = RepoGh()
    monkeypatch.setattr(lit, "GH_RUN", g)
    monkeypatch.setattr(lit, "_pace", lambda *a, **k: None)
    for i in range(10):
        lit.search("tc" if i % 2 else "axiom", f"q{i}", 2)
    assert len([c for c in g.calls if c[1:3] == ["search", "code"]]) == 10
    state = json.loads((lit.CACHE / "gh_budget.json").read_text())
    assert len(state["calls"]["code_search"]) == 10
    with pytest.raises(lit.Unavailable) as e:  # the 11th, from a "new process" (fresh FakeGh) shares the file
        lit.search("gh", "q11", 2, {"owner": "o"})
    assert e.value.code == "rate-limited" and "rate limit spent" in str(e.value)
    assert len([c for c in g.calls if c[1:3] == ["search", "code"]]) == 10
    lit.search("ghrepo", "other bucket", 2)  # search bucket is separate
    assert len(_search_calls(g)) == 11


def test_budget_remote_remaining_is_respected_and_refresh_is_throttled(net, monkeypatch):
    g = FakeGh(remaining=2)
    monkeypatch.setattr(lit, "GH_RUN", g)
    monkeypatch.setattr(lit, "_pace", lambda *a, **k: None)
    monkeypatch.setattr(lit.time, "time", lambda: 1.0e9 + 1)
    lit.search("tc", "a", 2)  # remote says reset far in the future, remaining 2
    lit.search("tc", "b", 2)
    with pytest.raises(lit.Unavailable):
        lit.search("tc", "c", 2)
    assert len([c for c in g.calls if c[1:3] == ["api", "rate_limit"]]) == 1  # one refresh within 30 s


def test_slow_mode_waits_for_local_window_then_proceeds(net, monkeypatch):
    clock = [1.0e9]
    monkeypatch.setattr(lit.time, "time", lambda: clock[0])
    slept = []

    def sl(s):
        slept.append(s)
        clock[0] += s
    monkeypatch.setattr(lit, "SLEEP", sl)
    monkeypatch.setattr(lit, "_pace", lambda *a, **k: None)
    g = FakeGh(remaining=1000)
    monkeypatch.setattr(lit, "GH_RUN", g)
    for i in range(10):
        lit.search("tc", f"q{i}", 2)
    with pytest.raises(lit.Unavailable):  # normal mode refuses
        lit.search("tc", "late", 2)
    monkeypatch.setattr(lit, "SLOW_FLAG", True)
    assert lit.search("tc", "late2", 2) and slept and slept[0] <= 60.5  # slow mode waited out the window


def test_slow_mode_refuses_when_reset_too_far(net, monkeypatch):
    monkeypatch.setattr(lit, "GH_RUN", FakeGh(remaining=0))  # reset far in the future
    monkeypatch.setattr(lit, "SLOW_FLAG", True)
    monkeypatch.setattr(lit, "_pace", lambda *a, **k: None)
    with pytest.raises(lit.Unavailable) as e:
        lit.search("tc", "x", 2)
    assert e.value.code == "rate-limited"


def test_all_degrades_gh_sources_to_skipped_when_spent(net, monkeypatch, tmp_path, capsys):
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path / "none"))
    monkeypatch.setattr(lit, "local_search", lambda *a, **k: [])
    monkeypatch.setattr(lit, "cache_search", lambda *a, **k: [])
    monkeypatch.setattr(lit, "reservoir_index", lambda load=True: None)
    monkeypatch.setattr(lit, "pa_index", lambda load=True: None)
    monkeypatch.setattr(lit, "_pace", lambda *a, **k: None)
    g = FakeGh(remaining=0)
    monkeypatch.setattr(lit, "GH_RUN", g)
    net({"hexagonmath.org": HEX, "rstation.ai": RST, "arxiv": ARXIV, "zbmath": ZB, "stackexchange": SE,
         "crossref": CROSSREF, "palomar-registry.org": {"entries": [], "next": None}, "lefttosolve.com": LTS})
    assert lit.main(["all", "Collatz", "--json"]) == 0
    out = json.loads(capsys.readouterr().out)
    assert not _search_calls(g)
    gh_skips = {s["source"] for s in out["skipped"] if s["code"] == "rate-limited"}
    assert {"tc", "axiom", "ghrepo", "fc", "oam"} <= gh_skips or {"tc", "axiom", "ghrepo"} <= gh_skips


@pytest.mark.network
def test_ghrepo_live_smoke(tmp_path, monkeypatch):
    if shutil.which("gh") is None or subprocess.run(["gh", "auth", "status"], capture_output=True).returncode:
        pytest.skip("gh missing or not authenticated")
    monkeypatch.setattr(lit, "CACHE", tmp_path / "lit_cache")
    h = lit.search("ghrepo", "collatz", 3, {"lang": "lean", "sort": "stars"})
    assert h and "/" in h[0]["id"] and "license" in h[0]


def test_all_deadline_times_out_slow_source(net, monkeypatch, capsys):
    import time

    def fake(s, q, n, o, r):
        if s == "zbmath":
            time.sleep(5)
        return _hits(s, 2)
    monkeypatch.setattr(lit, "search", fake)
    monkeypatch.setattr(lit, "cache_search", lambda q, n: [])
    t0 = time.monotonic()
    assert lit.main(["all", "collatz", "--deadline", "0.5", "--json", "--sources", "arxiv,zbmath,mo"]) == 0
    assert time.monotonic() - t0 < 3
    cap = capsys.readouterr()
    j = json.loads(cap.out)
    assert {h["source"] for h in j["hits"]} == {"arxiv", "mo"}
    assert [e["source"] for e in j["skipped"] if e["code"] == "timeout"] == ["zbmath"]
    assert j["skipped"][0]["text"] == "timeout after 0.5 s"
    assert j["summary"]["timeout"] == ["zbmath"] and j["summary"]["answered"] == 2
    assert "lit all: 3 sources, 2 answered, 1 timeout (zbmath) in" in cap.err


# ---------------------------------------------------------------- #287: --years / --from / credibility on live hits

def test_native_year_filters_for_crossref_openalex_s2(net, monkeypatch):
    monkeypatch.setattr(lit, "_need_key", lambda *a, **k: None)
    n = net({"api.crossref.org": CROSSREF, "api.openalex.org": {"results": []}, "api.semanticscholar.org": {"data": []}})
    for s in ("crossref", "openalex", "s2"):
        lit.search(s, "collatz", 3, {"years": "1970-1990"})
    urls = [c[0] for c in n.calls]
    assert "from-pub-date%3A1970%2Cuntil-pub-date%3A1990" in urls[0]
    assert "from_publication_date%3A1970-01-01%2Cto_publication_date%3A1990-12-31" in urls[1]
    assert "year=1970-1990" in urls[2]
    n2 = net({"api.crossref.org": CROSSREF})
    lit.search("crossref", "collatz", 3, {})
    assert "filter" not in n2.calls[0][0]


def test_all_years_filters_every_live_source_and_warns_per_undated_source(net, monkeypatch, capsys):
    def fake(src, q, n, o, r):
        h = [lit.hit(src, "old collatz paper", year=1976, url="https://x/1"), lit.hit(src, "new collatz paper", year=2020, url="https://x/2")]
        return h + [lit.hit(src, "undated collatz thing", url="https://x/3")] if src == "mo" else h
    monkeypatch.setattr(lit, "search", fake)
    monkeypatch.setattr(lit, "cache_search", lambda q, n: [])
    assert lit.main(["all", "collatz", "--years", "1970-1990", "--sources", "mo,crossref,openalex", "--json"]) == 0
    cap = capsys.readouterr()
    j = json.loads(cap.out)
    assert {h["title"] for h in j["hits"]} == {"old collatz paper"}  # nothing outside the window, from any live source
    assert "dropped 3 live hits outside the window and 1 without a year (mo)" in cap.err
    assert "lit: mo: has no per-hit year; 1 hit(s) dropped" in cap.err
    assert "crossref: has no per-hit year" not in cap.err


def test_arxiv_from_is_a_real_date_filter_in_lit_all(net, monkeypatch):
    n = net({"export.arxiv.org": ARXIV})
    lit.search("arxiv", "Tao almost all", 3, {"date_from": "2019-09-01"})
    assert "submittedDate%3A%5B201909010000%20TO%2020991231" in n.calls[0][0]  # --from alone: open upper end


def test_all_live_hits_carry_credibility_flags(net, monkeypatch, capsys):
    from principia import unified
    live = [lit.hit("crossref", "A complete proof of the Collatz conjecture", year=2020, doi="10.4236/jamp.2020.1",
                    snippet="Journal of Applied Mathematics and Physics", url="https://doi.org/10.4236/jamp.2020.1"),
            lit.hit("openalex", "Collatz notes", year=2021, doi="10.5281/zenodo.123", snippet="Zenodo (CERN)", url="https://doi.org/10.5281/zenodo.123")]
    for h in live:
        h.setdefault("signals", {})
        unified.live_credibility(h, __import__("principia.credibility", fromlist=["x"]))
    assert "claims full proof" in live[0]["red_flags"] and "venue: low-bar publisher" in live[0]["red_flags"]
    assert live[1]["signals"]["venue"] == "repository" and live[1]["trust"] == "preprint"
