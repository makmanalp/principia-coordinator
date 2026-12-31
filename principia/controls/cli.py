"""principia controls: run the cheap-test controls of docs/CONTROLS.md on a candidate.

  principia controls list [--json]                     registry: id, CONTROLS.md rows, world, label; manual rows
  principia controls run <id|id,id|row:N|all> --kind identity|chain|pair|density --input FILE
        [--worlds=-13,-11,-7,-5,-1,1,5,7,11,13,5x+1] [--mode auto|scaled|literal] [--samples N] [--depth k] [--label L] [--meta k=v,k=v] [--json]
        [--chunk N] [--jobs J] [--out DIR] [--in-process] [--max-mem-mb 3000] [--min-free-gb 1]
        one line per control: verdict (breaks | blind | sees | holds | n.a.), mode, counts, first witness
  principia controls matrix --kind K --input FILE [--name APPROACH] [same options]
        the cell row of one approach across all controls, as JSON (for work/viz-ideas)
  principia controls check --kind K --input FILE [--predict FILE|id=verdict,...] [--name N] [--md] [--json]
        the front door: every control applicable to the kind, one compact table (misses first when predicting);
        --md = findings-note block, --json = matrix.json cells (docs/CHEAP-TESTS.md)
  principia controls template --kind K                 a minimal commented example input of that kind
  principia controls map <id> --kind K --input FILE --start S --count C [--prior JSON] --out CELL.jsonl [same]
        one chunk of one cell; appends one JSON line and exits (what `run` spawns per chunk)
  principia controls reduce <dir|cell.jsonl ...> [--json]   merge chunk lines into the cell verdicts

Map/reduce (default): every (control, chunk) runs in its own short-lived process that streams --chunk items
(identity rows, chain buyer positions, pair n, density n; defaults 2000 / 2000 / 2000 / 100000) and writes one
line to DIR/<control>.jsonl; controls run one after another, at most --jobs J cells at once.  Each process
aborts cleanly above --max-mem-mb (RLIMIT_AS on Linux, an RSS check every few hundred items everywhere) and
every run refuses to start, or stops, below --min-free-gb free disk.  --in-process: the same chunks in this
process (small inputs only).  Never `run all` on a big input without --chunk.
  principia controls cycle WORD [--d D]                row 3: rational cycle x* = dP/(2^A-3^n) of a 0/1 parity word

Labels: cycle | visits:v | mod:q | entrance:m | avoids:y (default: the control's own).  Input formats: skills/principia-cli/controls-reference.md.
Verdicts: breaks = the candidate's mechanics fail there (the control has teeth); blind = mechanics go through
although the control's conclusion is false there; holds = mechanics go through and no failure was sampled.
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import sys
import tempfile

from principia import guard

from . import adapters, check, checks, mapred, registry


def _meta(s):
    out = {}
    for kv in filter(None, (s or "").split(",")):
        k, _, v = kv.partition("=")
        out[k.strip()] = int(v) if v.strip().lstrip("-").isdigit() else v.strip()
    if "arm" in out and isinstance(out["arm"], str):
        out["arm"] = [int(x) for x in out["arm"].split(":")]
    return out


def _short(counts):
    return " ".join("%s=%s" % kv for kv in counts.items() if kv[0] != "table")


def _kw(a):
    kw = dict(mode=a.mode, label=a.label)
    if a.samples:
        kw["samples"] = a.samples
    if a.depth:
        kw["depth"] = a.depth
    return kw


LARGE_FACTOR = 10  # an input is "large" past this many default chunks of items


def _refuse_large(ctls, a):
    """`controls run all` (and matrix/check, which run every control) on a large input needs an explicit --chunk."""
    if a.chunk is not None or (len(ctls) < 5 and a.cmd == "run" and a.controls != "all"):
        return
    cand = adapters.load(a.input, a.kind, _meta(a.meta))
    n, lim = adapters.input_items(a.kind, cand, a.samples), LARGE_FACTOR * mapred.DEFAULT_CHUNK[a.kind]
    if n > lim:
        raise ValueError("refusing to run %d controls on a large %s input (~%d items per control, limit %d without "
                         "--chunk): pass --chunk N (e.g. --chunk %d) so each process stays small, or name fewer controls"
                         % (len(ctls), a.kind, n, lim, mapred.DEFAULT_CHUNK[a.kind]))


def _warn_shape(ctls: list, a: argparse.Namespace) -> None:
    """one loud stderr line when the candidate's own pair arms, run literally, were copied by shape into a 3x+d
    world.  (w1091 also says so in its result; the other worlds' verdicts are unchanged.)"""
    if a.kind != "pair":
        return
    arms = adapters.load(a.input, a.kind, _meta(a.meta)).get("arms")
    if arms is None:
        return
    hits = []
    for ctl in ctls:
        literal = a.mode != "scaled" and not (a.mode == "auto" and arms == ctl.facts.get("transport_pair"))
        if literal and (msg := adapters.shape_warning(ctl, arms)):
            hits.append((ctl.id, msg))
    if hits:
        print("principia controls: %s [%s]" % (hits[0][1], ", ".join(h[0] for h in hits)), file=sys.stderr)


def _run_all(ctls, a):
    _warn_shape(ctls, a)
    if a.chunk is not None and a.chunk < 1:
        raise ValueError("--chunk must be >= 1")
    _refuse_large(ctls, a)
    if a.in_process:
        guard.check_disk(".", a.min_free_gb)
        guard.limit_memory(a.max_mem_mb)
        w = guard.Watch(a.max_mem_mb, a.min_free_gb)
        cand = adapters.load(a.input, a.kind, _meta(a.meta))
        out = []
        for c in ctls:
            out.append(adapters.run(c, a.kind, cand, chunk=a.chunk, tick=w, **_kw(a)))
            c._world = None                     # drop the control's caches before the next one
        return out
    opts = dict(mode=a.mode, samples=a.samples, depth=a.depth, label=a.label, meta=a.meta)
    tmp = None
    if a.out:
        outdir = a.out
    else:
        tmp = outdir = tempfile.mkdtemp(prefix="controls-")
    try:
        res, stats = mapred.run_cells(ctls, a.kind, a.input, opts, a.chunk, a.jobs, outdir, a.max_mem_mb,
                                      a.min_free_gb)
    finally:
        if tmp:
            shutil.rmtree(tmp, ignore_errors=True)
    top = max(stats, key=lambda s: s["peak_mb"])
    print("map/reduce: %d cells, %d chunks, peak RSS per cell %.0f MB (%s)%s" % (
        len(stats), sum(s["chunks"] for s in stats), top["peak_mb"], top["control"],
        ", chunk lines in " + outdir if a.out else ""), file=sys.stderr)
    return res


def _map_one(a):
    """`controls map`: one chunk of one cell, appended as one JSON line to --out."""
    guard.check_disk(os.path.dirname(os.path.abspath(a.out)), a.min_free_gb)
    guard.limit_memory(a.max_mem_mb)
    w = guard.Watch(a.max_mem_mb, a.min_free_gb, path=os.path.dirname(os.path.abspath(a.out)),
                    label="%s chunk at %d" % (a.controls, a.start))
    ctl = registry.get(a.controls)
    cand = adapters.load(a.input, a.kind, _meta(a.meta))
    line = adapters.map_cell(ctl, a.kind, cand, a.start, a.count, json.loads(a.prior or "{}"), w, **_kw(a))
    w.check()
    line["rss_mb"] = round(guard.rss_mb(), 1)
    mapred.append_line(a.out, line)
    return 0


def _print(res, as_json):
    for r in res:
        if as_json:
            print(json.dumps(r))
            continue
        print("%-12s %-6s %-8s %s%s%s" % (r["control"], r["verdict"], r["mode"] or "-", _short(r["counts"]),
                                         "  | " + r["witness"] if r["witness"] else "",
                                         "  | " + r["note"] if r["note"] else ""))


DASH_VALUE_OPTS = ("--worlds",)


def join_dash_values(argv: list[str]) -> list[str]:
    """`--worlds -13,-11` -> `--worlds=-13,-11`: argparse before 3.14 reads a value that starts with '-' (and is
    not a plain negative number) as an option and fails with 'expected one argument'."""
    out: list[str] = []
    i = 0
    while i < len(argv):
        if argv[i] in DASH_VALUE_OPTS and i + 1 < len(argv) and argv[i + 1].startswith("-") \
                and not argv[i + 1].startswith("--"):
            out.append("%s=%s" % (argv[i], argv[i + 1]))
            i += 2
            continue
        out.append(argv[i])
        i += 1
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(prog="principia controls", description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("list")
    p.add_argument("--json", action="store_true")
    for name in ("run", "matrix", "map", "check"):
        p = sub.add_parser(name)
        if name in ("run", "map"):
            p.add_argument("controls")
        if name == "run":
            p.add_argument("--json", action="store_true")
        if name == "check":
            p.add_argument("--name", help="approach name (default: the input file name)")
            p.add_argument("--predict", help="expected verdicts: FILE (JSON or id=verdict lines) or id=verdict,id=verdict;"
                           " keys: control id, row:N, *")
            p.add_argument("--md", action="store_true", help="markdown block for a findings note")
            p.add_argument("--json", action="store_true", help="cells in the shape of work/matrix/matrix.json")
        if name == "matrix":
            p.add_argument("--name", help="approach name (default: the input file name)")
        if name == "map":
            p.add_argument("--start", type=int, default=0)
            p.add_argument("--count", type=int)
            p.add_argument("--prior", help="JSON counts of the earlier chunks (chain: buyers, unlocated)")
            p.add_argument("--out", required=True, help="cell .jsonl to append the chunk line to")
        else:
            p.add_argument("--chunk", type=int, help="items per map process (default per kind: %s)" % ", ".join(
                "%s %d" % kv for kv in mapred.DEFAULT_CHUNK.items()))
            p.add_argument("--jobs", type=int, default=1, help="cells at once (default 1)")
            p.add_argument("--out", help="keep the chunk lines in DIR/<control>.jsonl (default: a temp dir)")
            p.add_argument("--in-process", action="store_true", help="no subprocesses (small inputs only)")
        p.add_argument("--max-mem-mb", type=int, default=guard.MAX_MEM_MB, help="per-process cap (default %(default)s)")
        p.add_argument("--mem-gb", type=float, help="same cap in GB (overrides --max-mem-mb; 0 = no cap). RLIMIT_AS on "
                       "Linux; macOS refuses rlimits, so there the RSS check every few hundred items is the cap")
        p.add_argument("--min-free-gb", type=float, default=guard.MIN_FREE_GB,
                       help="refuse/abort below this free disk (default %(default)s)")
        p.add_argument("--kind", required=True, choices=sorted(adapters.RUNNERS))
        p.add_argument("--input", required=True)
        p.add_argument("--mode", default="auto", choices=("auto", "scaled", "literal"))
        p.add_argument("--samples", type=int)
        p.add_argument("--depth", type=int)
        p.add_argument("--label")
        p.add_argument("--worlds", help="3x+d worlds for `all` / matrix / check, e.g. --worlds=-13,-11,-7,-5,-1,1,5,7,11,13,5x+1 "
                       "(d odd, prime to 3; default: every registered control = +-1,+-5,+-7,11,-11,+-13,.. + 5x+1)")
        p.add_argument("--meta", help="stage data for TSV inputs, e.g. clock=7,modulus=1152,initial=82,bound_bits=54")
    p = sub.add_parser("template")
    p.add_argument("--kind", required=True, choices=check.KINDS)
    p = sub.add_parser("reduce")
    p.add_argument("paths", nargs="+")
    p.add_argument("--json", action="store_true")
    p = sub.add_parser("cycle")
    p.add_argument("word")
    p.add_argument("--d", type=int, default=1)
    a = ap.parse_args(join_dash_values(list(sys.argv[1:] if argv is None else argv)))
    if getattr(a, "mem_gb", None) is not None:
        a.max_mem_mb = guard.mem_mb_from_gb(a.mem_gb)

    if a.cmd == "list":
        rows = [{"id": c.id, "rows": c.rows, "name": c.name, "world": c.world.map.name, "label": c.label_spec,
                 "scaled": c.scalable, "facts": c.facts} for c in registry.CONTROLS.values()]
        if a.json:
            print(json.dumps({"controls": rows, "manual": registry.MANUAL}, indent=1))
            return 0
        for r in rows:
            print("%-12s rows %-10s %-14s %-12s %s" % (r["id"], ",".join(map(str, r["rows"])), r["world"],
                                                     r["label"], r["name"]))
        print("manual / dedicated rows:")
        for row, why in sorted(registry.MANUAL.items()):
            print("  row %-3d %s" % (row, why))
        return 0
    if a.cmd == "template":
        sys.stdout.write(check.template(a.kind))
        return 0
    if a.cmd == "cycle":
        try:
            print(json.dumps(checks.rational_cycle(a.word, a.d)))
        except ValueError as e:
            print("principia controls: %s" % e, file=sys.stderr)
            return 2
        return 0
    try:
        if a.cmd == "map":
            return _map_one(a)
        if a.cmd == "reduce":
            _print(mapred.reduce_paths(a.paths), a.json)
            return 0
        if a.cmd == "check":
            print(check.check(a, _run_all))
            return 0
        if a.cmd == "run" and a.controls != "all":
            ctls = registry.select(a.controls)
        else:
            ctls = registry.select_worlds(a.worlds)
        res = _run_all(ctls, a)
    except (guard.GuardError, mapred.CellError, MemoryError) as e:
        print("principia controls: %s" % (e if str(e) else guard.rlimit_message(getattr(a, "max_mem_mb", 0))),
              file=sys.stderr)
        return 3
    except (KeyError, ValueError, OSError) as e:
        print("principia controls: %s" % (e.args[0] if e.args else e), file=sys.stderr)
        return 2
    if a.cmd == "matrix":
        name = a.name or os.path.basename(a.input)
        print(json.dumps({"approach": name, "kind": a.kind, "input": a.input,
                          "cells": {r["control"]: {**{k: r[k] for k in ("verdict", "rows", "mode", "witness")},
                                                    "counts": {k: v for k, v in r["counts"].items() if k != "table"}}
                                    for r in res}}, indent=1))
        return 0
    _print(res, a.json)
    return 0
