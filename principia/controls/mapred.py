"""Map/reduce driver for `principia controls run|matrix`: each (control, chunk) cell is one short-lived process.

Map: `principia controls map <control> --start S --count C --prior JSON --out CELL.jsonl ...` evaluates one
chunk (streaming its items), appends ONE JSON line (counts, first witnesses, verdict ingredients, its peak RSS)
to CELL.jsonl and exits, so its memory goes back to the OS.  Reduce: adapters.reduce_cell over a cell's lines,
exactly the single-process verdict.  Cells run sequentially over controls, at most `jobs` at once; the chunks
of one cell run in order (the chain stopping rule needs the earlier counts, passed as --prior).
"""
from __future__ import annotations

import glob
import json
import os
import subprocess
import sys
import threading
from concurrent.futures import ThreadPoolExecutor

from principia import guard, paths

from . import adapters, registry

DEFAULT_CHUNK = {"identity": 2000, "chain": 2000, "pair": 2000, "density": 100000}
_BOOT = ("import sys; sys.path.insert(0, sys.argv[1]); from principia.controls.cli import main; "
         "sys.exit(main(sys.argv[2:]))")


class CellError(RuntimeError):
    pass


def read_lines(path):
    with open(path) as fh:
        return [json.loads(ln) for ln in fh if ln.strip()]


def append_line(path, line):
    data = (json.dumps(line) + "\n").encode()
    fd = os.open(path, os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o644)
    try:
        os.write(fd, data)
    finally:
        os.close(fd)


def map_argv(ctl_id, kind, inp, opts, start, count, prior, out, max_mb, min_gb):
    """the command line of one map process (opts: mode, samples, depth, label, meta as given to `run`)."""
    argv = [sys.executable, "-I", "-c", _BOOT, str(paths.ROOT), "map", ctl_id, "--kind", kind,
            "--input", os.path.abspath(inp), "--start", str(start), "--count", str(count),
            "--prior", json.dumps(prior), "--out", out, "--max-mem-mb", str(max_mb), "--min-free-gb", str(min_gb)]
    for k in ("mode", "samples", "depth", "label", "meta"):
        if opts.get(k) is not None:
            argv += ["--" + k, str(opts[k])]
    return argv


def run_cell(ctl, kind, inp, opts, chunk, outdir, max_mb, min_gb, stop=None):
    """all chunks of one cell, each in its own process; returns (result, stats)."""
    path = os.path.join(outdir, ctl.id + ".jsonl")
    if os.path.exists(path):
        os.unlink(path)
    lines, start = [], 0
    while True:
        if stop is not None and stop.is_set():
            raise CellError("%s: stopped (another cell failed)" % ctl.id)
        guard.check_disk(outdir, min_gb, what="%s: aborted mid-run" % ctl.id)
        r = subprocess.run(map_argv(ctl.id, kind, inp, opts, start, chunk, adapters.prior_of(lines), path,
                                    max_mb, min_gb), capture_output=True, text=True, cwd=str(paths.ROOT))
        if r.returncode:
            msg = (r.stderr.strip().splitlines() or ["exit %d" % r.returncode])[-1]
            raise CellError("%s chunk at %d: %s" % (ctl.id, start, msg))
        got = read_lines(path)
        if len(got) != len(lines) + 1:
            raise CellError("%s chunk at %d: map wrote %d lines, expected 1" % (ctl.id, start, len(got) - len(lines)))
        lines = got
        if lines[-1]["done"]:
            break
        start += lines[-1]["count"]
    peak = max(ln.get("rss_mb", 0) for ln in lines)
    return adapters.reduce_cell(lines), {"control": ctl.id, "chunks": len(lines), "peak_mb": peak, "file": path}


def run_cells(ctls, kind, inp, opts, chunk=None, jobs=1, outdir=None, max_mb=guard.MAX_MEM_MB,
              min_gb=guard.MIN_FREE_GB):
    """every control through the map/reduce path; results in the order of `ctls`, plus per-cell stats."""
    chunk = chunk or DEFAULT_CHUNK[kind]
    os.makedirs(outdir, exist_ok=True)
    guard.check_disk(outdir, min_gb)
    stop = threading.Event()

    def one(ctl):
        try:
            return run_cell(ctl, kind, inp, opts, chunk, outdir, max_mb, min_gb, stop)
        except BaseException:
            stop.set()
            raise

    if jobs <= 1:
        out = [one(c) for c in ctls]
    else:
        with ThreadPoolExecutor(max_workers=jobs) as ex:
            futs = [ex.submit(one, c) for c in ctls]
            out = [f.result() for f in futs]
    return [o[0] for o in out], [o[1] for o in out]


def reduce_paths(paths_):
    """`principia controls reduce`: chunk lines from .jsonl files or directories of them -> cell results, in
    registry order (then file order for unknown ids)."""
    files = []
    for p in paths_:
        files += sorted(glob.glob(os.path.join(p, "*.jsonl"))) if os.path.isdir(p) else [p]
    cells = {}
    for f in files:
        for ln in read_lines(f):
            cells.setdefault((ln["control"], ln["kind"]), []).append(ln)
    order = {cid: i for i, cid in enumerate(registry.CONTROLS)}
    keys = sorted(cells, key=lambda k: (order.get(k[0], len(order)), k))
    return [adapters.reduce_cell(cells[k]) for k in keys]
