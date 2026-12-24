"""principia/pacer.py (#554): per-host slots shared across processes, backoff, and the side-by-side source loop.
Fake clock and fake hosts; no network."""

from __future__ import annotations

import importlib.util
import io
import json
import threading
import time
import urllib.error
from email.message import Message
from email.utils import formatdate
from pathlib import Path
from typing import Any

import pytest

from principia import lit, pacer, paths

D = Path(__file__).resolve().parent.parent / "work" / "corpus"
spec = importlib.util.spec_from_file_location("fresh_pacer", D / "fresh.py")
assert spec and spec.loader
fresh = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fresh)


class Clock:
    def __init__(self) -> None:
        self.t = 1000.0
        self.slept: list[float] = []

    def __call__(self) -> float:
        return self.t

    def sleep(self, s: float) -> None:
        self.slept.append(round(s, 3))
        self.t += s


def two(tmp_path: Path) -> tuple[Clock, pacer.Pacer, pacer.Pacer]:
    """Two instances on one state file, as two processes would be."""
    c, f = Clock(), tmp_path / "pace.json"
    return c, pacer.Pacer(f, c, c.sleep), pacer.Pacer(f, c, c.sleep)


def http_error(code: int, retry_after: str | None = None) -> urllib.error.HTTPError:
    h = Message()
    if retry_after:
        h["Retry-After"] = retry_after
    return urllib.error.HTTPError("u", code, "no", h, io.BytesIO(b""))


def test_two_processes_share_a_host_s_slots(tmp_path: Path) -> None:
    c, a, b = two(tmp_path)
    assert a.wait("export.arxiv.org") and c.slept == []
    assert b.wait("export.arxiv.org") and c.slept == [3.1]
    assert a.wait("export.arxiv.org") and c.slept == [3.1, 3.1]
    assert b.wait("api.crossref.org") and len(c.slept) == 2  # another host: no wait


def test_retry_after_is_honoured_by_the_other_process(tmp_path: Path) -> None:
    c, a, b = two(tmp_path)
    assert a.penalise("zenodo.org", 40) == 40
    assert b.penalised("zenodo.org")
    assert b.wait("zenodo.org") and c.slept == [40]


def test_backoff_doubles_is_capped_and_resets_on_success(tmp_path: Path) -> None:
    c, a, b = two(tmp_path)
    assert [a.penalise("api.osf.io") for _ in range(3)] == [5, 10, 20]
    assert b.penalise("api.osf.io", 10**6) == pacer.CAP
    assert [a.penalise("api.osf.io") for _ in range(20)][-1] == pacer.CAP
    b.ok("api.osf.io")
    assert a.penalise("api.osf.io") == 5


def test_wait_refuses_a_slot_past_the_deadline_without_sleeping(tmp_path: Path) -> None:
    c, a, _ = two(tmp_path)
    a.penalise("export.arxiv.org", 300)
    assert not a.wait("export.arxiv.org", deadline=c.t + 60) and c.slept == []


def test_retry_after_forms() -> None:
    assert pacer.retry_after({"Retry-After": "7"}) == 7
    assert pacer.retry_after({"Retry-After": formatdate(1060, usegmt=True)}, 1000) == 60
    assert pacer.retry_after({"Retry-After": "soon"}) is None
    assert pacer.retry_after(None) is None


def test_a_damaged_or_unwritable_state_file_never_stops_a_fetch(tmp_path: Path) -> None:
    f = tmp_path / "pace.json"
    f.write_text("{not json")
    c = Clock()
    assert pacer.Pacer(f, c, c.sleep).wait("zenodo.org")
    assert "zenodo.org" in json.loads(f.read_text())
    blocked = pacer.Pacer(f / "under-a-file.json", c, c.sleep)
    assert blocked.wait("zenodo.org") and blocked.wait("zenodo.org")
    assert c.slept == [2.0]  # still paced within the process


def test_default_state_file_is_in_the_data_root() -> None:
    assert pacer.Pacer().path == paths.data_root() / "log" / "pace.json"


def test_fresh_get_waits_out_a_429_and_tells_other_processes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    c, a, b = two(tmp_path)
    monkeypatch.setattr(fresh, "PACER", a)
    calls: list[float] = []

    def opener(req: Any, timeout: float) -> io.BytesIO:
        calls.append(c.t)
        if len(calls) == 1:
            raise http_error(429, "25")
        return io.BytesIO(b"ok")

    u = "http://export.arxiv.org/api/query"
    assert fresh.get(u, opener=opener, sleep=c.sleep) == (b"ok", "")
    assert calls == [1000.0, 1025.0]
    assert "export.arxiv.org" in b._read()


def test_lit_reports_rate_limited_instead_of_sitting_out_a_long_backoff(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    slept: list[float] = []
    monkeypatch.setattr(lit, "SLEEP", slept.append)
    pacer.Pacer().penalise("export.arxiv.org", 500)  # e.g. by the nightly
    with pytest.raises(lit.Unavailable) as e:
        lit._pace("arxiv")
    assert e.value.code == "rate-limited" and slept == []


def test_lit_429_pushes_the_shared_slot_back(monkeypatch: pytest.MonkeyPatch) -> None:
    def refuse(req: Any, timeout: float) -> Any:
        raise http_error(429, "30")

    monkeypatch.setattr(lit, "_urlopen", refuse)
    monkeypatch.setattr(lit, "SLEEP", lambda s: None)
    with pytest.raises(urllib.error.HTTPError):
        lit.fetch("http://export.arxiv.org/api/query", pace="arxiv", tries=1)
    assert pacer.Pacer().penalised("export.arxiv.org")


def run_main(tmp_path: Path, sources: str, deadline: str) -> None:
    fresh.main(
        [str(tmp_path / "o.json"), "--sources", sources, "--source-deadline", deadline]
        + ["--state", str(tmp_path / "state.json"), "--no-record"]
        + ["--since", "2026-12-01"]
    )


def paper(title: str, src: str) -> dict[str, Any]:
    return dict(title=title, year=2026, doi="10.1/same", src=src, abstract="")


def test_a_slow_host_does_not_delay_a_fast_one_and_order_still_decides_duplicates(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    fast_done = threading.Event()
    seen: list[bool] = []

    def slow(col: Any, src: Any) -> None:
        seen.append(fast_done.wait(5))  # would time out if sources ran in turn
        col.add(paper("Collatz, the slow source's record", "slow"), src)

    def fast(col: Any, src: Any) -> None:
        col.add(paper("Collatz, the fast source's record", "fast"), src)
        fast_done.set()

    monkeypatch.setitem(fresh.RUNNERS, "slow", slow)
    monkeypatch.setitem(fresh.RUNNERS, "fast", fast)
    run_main(tmp_path, "slow,fast", "30")
    assert seen == [True]
    got = json.loads((tmp_path / "o.json").read_text())
    assert [x["src"] for x in got.values()] == ["slow"]  # first in --sources wins


def test_a_hung_source_is_left_behind_with_what_it_found(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    release = threading.Event()

    def hung(col: Any, src: Any) -> None:
        col.add(paper("Collatz found before the hang", "hung"), src)
        release.wait(30)

    monkeypatch.setitem(fresh.RUNNERS, "hung", hung)
    t0 = time.monotonic()
    try:
        run_main(tmp_path, "hung", "0.2")
    finally:
        release.set()
    assert time.monotonic() - t0 < 10
    out = capsys.readouterr().out
    assert "hung     budget   1 new hits" in out and "INCOMPLETE" in out


def test_eval_does_not_warn_about_a_missing_pacer_state_file() -> None:
    """The first eval run with the pacer warned "rows that need it score as misses" about log/pace.json."""
    path = Path(__file__).resolve().parent.parent / "tools" / "lit_eval.py"
    s = importlib.util.spec_from_file_location("lit_eval_pacer", path)
    assert s and s.loader
    ev = importlib.util.module_from_spec(s)
    s.loader.exec_module(ev)
    row = dict(name="pace", exists=False, same_as_main=None, path="x", how="data-root")
    assert ev.fingerprint_warnings([row]) == []


def test_fetchers_share_the_one_table_and_keep_their_own_limits(  # #556
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(pacer, "SHARED_PATH", tmp_path / "pace.json")
    assert {u: gap for u, (_h, gap) in pacer.USERS.items()} == {
        "zenodo_lean": 3.0,
        "zenodo_links": 1.2,
        "latex_stmts": 3.1,
        "fringe": 0.25,
        "oa": 0.35,
    }
    slept: list[float] = []
    pacer.take("zenodo_lean", sleep=slept.append)
    pacer.take("zenodo_links", sleep=slept.append)  # same host: waits out lean's 3 s
    assert len(slept) == 1 and 2.5 < slept[0] <= 3.0


def test_paced_429_pushes_the_host_back_for_everyone(  # #556
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import email.message
    import urllib.error

    monkeypatch.setattr(pacer, "SHARED_PATH", tmp_path / "pace.json")
    hdrs = email.message.Message()
    hdrs["Retry-After"] = "120"

    def busy() -> None:
        raise urllib.error.HTTPError("u", 429, "slow down", hdrs, None)

    with pytest.raises(urllib.error.HTTPError):
        pacer.paced("zenodo_lean", busy, sleep=lambda s: None)
    assert pacer.shared().penalised("zenodo.org")
