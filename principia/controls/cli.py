"""principia controls: run the cheap-test controls of docs/CONTROLS.md on a candidate.

  principia controls list [--json]                     registry: id, CONTROLS.md rows, world, label; manual rows
  principia controls run <id|id,id|row:N|all> --kind identity|chain|pair|density --input FILE
        [--mode auto|scaled|literal] [--samples N] [--depth k] [--label L] [--meta k=v,k=v] [--json]
        one line per control: verdict (breaks | blind | sees | holds | n.a.), mode, counts, first witness
  principia controls matrix --kind K --input FILE [--name APPROACH] [same options]
        the cell row of one approach across all controls, as JSON (for work/viz-ideas)
  principia controls cycle WORD [--d D]                row 3: rational cycle x* = dP/(2^A-3^n) of a 0/1 parity word

Labels: cycle | visits:v | mod:q | entrance:m (default: the control's own).  Input formats: docs/CLI.md.
Verdicts: breaks = the candidate's mechanics fail there (the control has teeth); blind = mechanics go through
although the control's conclusion is false there; holds = mechanics go through and no failure was sampled.
"""
from __future__ import annotations

import argparse
import json
import sys

from . import adapters, checks, registry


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


def _run_all(ctls, a):
    cand = adapters.load(a.input, a.kind, _meta(a.meta))
    kw = dict(mode=a.mode, label=a.label)
    if a.samples:
        kw["samples"] = a.samples
    if a.depth:
        kw["depth"] = a.depth
    return [adapters.run(c, a.kind, cand, **kw) for c in ctls]


def main(argv=None):
    ap = argparse.ArgumentParser(prog="principia controls", description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("list")
    p.add_argument("--json", action="store_true")
    for name in ("run", "matrix"):
        p = sub.add_parser(name)
        if name == "run":
            p.add_argument("controls")
            p.add_argument("--json", action="store_true")
        else:
            p.add_argument("--name", help="approach name (default: the input file name)")
        p.add_argument("--kind", required=True, choices=sorted(adapters.RUNNERS))
        p.add_argument("--input", required=True)
        p.add_argument("--mode", default="auto", choices=("auto", "scaled", "literal"))
        p.add_argument("--samples", type=int)
        p.add_argument("--depth", type=int)
        p.add_argument("--label")
        p.add_argument("--meta", help="stage data for TSV inputs, e.g. clock=7,modulus=1152,initial=82,bound_bits=54")
    p = sub.add_parser("cycle")
    p.add_argument("word")
    p.add_argument("--d", type=int, default=1)
    a = ap.parse_args(argv)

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
    if a.cmd == "cycle":
        print(json.dumps(checks.rational_cycle(a.word, a.d)))
        return 0
    try:
        ctls = registry.select(a.controls) if a.cmd == "run" else list(registry.CONTROLS.values())
        res = _run_all(ctls, a)
    except (KeyError, ValueError, OSError) as e:
        print("principia controls: %s" % (e.args[0] if e.args else e), file=sys.stderr)
        return 2
    if a.cmd == "matrix":
        import os
        name = a.name or os.path.basename(a.input)
        print(json.dumps({"approach": name, "kind": a.kind, "input": a.input,
                          "cells": {r["control"]: {**{k: r[k] for k in ("verdict", "rows", "mode", "witness")},
                                                    "counts": {k: v for k, v in r["counts"].items() if k != "table"}}
                                    for r in res}}, indent=1))
        return 0
    for r in res:
        if a.json:
            print(json.dumps(r))
            continue
        print("%-12s %-6s %-8s %s%s%s" % (r["control"], r["verdict"], r["mode"] or "-", _short(r["counts"]),
                                         "  | " + r["witness"] if r["witness"] else "",
                                         "  | " + r["note"] if r["note"] else ""))
    return 0
