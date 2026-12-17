"""Run sources in parallel and collect one SourceResult each, in the caller's order. Nothing raises past here.

Per-host pacing is lit._pace (a timestamp file per host, shared across processes, plus a per-host lock so threads of
one process queue instead of racing). A source still running at the deadline becomes a `timeout` result; its daemon
thread is left behind so a hung source cannot block exit.
"""
import time

from principia.litsrc import base

WORKERS = 6


def run_one(name, q, n, opts=None, refresh=False):
    from principia import litsrc
    return litsrc.get(name).search(q, n, opts or {}, refresh)


def run_many(names, q, n, opts_for=None, refresh=False, deadline=60.0, workers=WORKERS):
    """-> [SourceResult] in `names` order. opts_for(name) -> opts dict (default {})."""
    from principia import lit

    def one(s):
        return s, run_one(s, q, n, (opts_for or (lambda _s: {}))(s), refresh)

    t0 = time.monotonic()
    done = lit._fan_out(list(names), one, deadline, workers=workers) if names else {}
    out = []
    for s in names:
        r = done.get(s)
        if r is None:
            r = base.SourceResult(s, None, "timeout", f"timeout after {deadline:g} s", "retry with --slow or --deadline N",
                                  elapsed=round(time.monotonic() - t0, 3))
        out.append(r)
    return out
