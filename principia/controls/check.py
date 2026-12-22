"""principia controls check / template: the one-step front door to the cheap tests (docs/CHEAP-TESTS.md).

  principia controls check --kind K --input FILE [--predict FILE|id=verdict,...] [--name NAME] [--md] [--json]
        run every control applicable to the kind (bounded map/reduce defaults), print one compact table
  principia controls template --kind K       a minimal, commented example input of that kind

Standalone: stdlib only, touches no config, credentials or log/.
"""
from __future__ import annotations
import pathlib

import json
import os
import subprocess

from principia import __version__

from . import adapters, registry  # noqa: F401

KINDS = ("identity", "chain", "pair", "density")

TEMPLATES = {
    "identity": """# identity: rows "xc xs i yc ys j" mean T^i(xc + xs t) = T^j(yc + ys t) for all integers t.
# One identity per line; no equals signs in comments. This one: T^3(8t+4) = T^3(8t+5) = 3t+2.
4 8 3 5 8 3
""",
    "chain": """# chain: a Sheet/Chain call table, tab separated: leaf depth leaf_const hop backwards clock w helper_const.
# Stage data goes on the line below (clock, modulus, initial, bound_bits; the arm x -> 9x-1 is the default).
# clock=7 modulus=1152 initial=82 bound_bits=54
""" + ('000000\t6\t82\t0\t0\t63\t0\t8105243773813138\n000000\t6\t82\t1\t1\t64\t2\t145894387928634514\n000000\t6\t82\t2\t0\t58\t1\t759866603758354\n000000\t6\t82\t3\t0\t44\t0\t15459525010\n000000\t6\t82\t4\t1\t43\t0\t7729759378\n000000\t6\t82\t5\t1\t40\t0\t966219922\n000000\t6\t82\t6\t0\t47\t0\t123676407442\n000000\t6\t82\t7\t1\t43\t0\t7729775506\n000000\t6\t82\t8\t1\t35\t0\t30194578\n000000\t6\t82\t9\t1\t40\t0\t966245266\n000000\t6\t82\t10\t0\t38\t1\t724744594\n000000\t6\t82\t11\t0\t35\t3\t815332114\n000000\t6\t82\t12\t1\t36\t1\t181184914\n000000\t6\t82\t13\t0\t40\t0\t966563218\n000000\t6\t82\t14\t1\t32\t4\t305826706\n000000\t6\t82\t15\t0\t33\t0\t7550866\n000000\t6\t82\t16\t1\t36\t0\t60406930\n000010\t6\t93394\t0\t0\t43\t0\t8803822784914\n000010\t6\t93394\t1\t1\t47\t4\t11409754329261586\n000010\t6\t93394\t2\t1\t51\t1\t6761335898825362\n000010\t6\t93394\t3\t1\t46\t2\t633875240548882\n000010\t6\t93394\t4\t0\t49\t0\t563444658305938\n000010\t6\t93394\t5\t1\t32\t1\t12896224786\n000010\t6\t93394\t6\t0\t43\t0\t8803822900114\n000010\t6\t93394\t7\t0\t34\t2\t154754699410\n000010\t6\t93394\t8\t1\t32\t0\t4298741650\n000010\t6\t93394\t9\t1\t33\t3\t232132069522\n000010\t6\t93394\t10\t1\t28\t5\t65287144594\n000010\t6\t93394\t11\t1\t41\t0\t2200955909266\n000010\t6\t93394\t12\t1\t37\t0\t137559744658\n000010\t6\t93394\t13\t1\t34\t0\t17194968082\n'),
    "pair": json.dumps({"_comment": "pair: do P(1 + 3^a n) and P(2 + 3^a n) merge? Or give class [c, s] and arms "
                        "[[slope, const], ...]; optional leaves_file (lastline.c leaves).", "a": 6}, indent=1) + "\n",
    "density": json.dumps({"_comment": "density: the stated bound on the count of failing (quantity fail) or reaching "
                           "(quantity reach) starts below x, bound <= or >=, f a formula in x: write log(x), log2(x), sqrt(x), not math.log(x).",
                           "quantity": "fail", "bound": ">=", "f": "x**0.65", "xmin": 1024, "step": 1, "odd": False},
                          indent=1) + "\n",
}


def template(kind):
    if kind not in TEMPLATES:
        raise ValueError("kind must be one of %s" % ", ".join(KINDS))
    return TEMPLATES[kind]


def version():
    """tool version plus the git commit when run from a clone (best effort, never raises)."""
    try:
        root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
        c = subprocess.run(["git", "-C", root, "rev-parse", "--short", "HEAD"], capture_output=True, text=True,
                           timeout=5).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        c = ""
    return "principia-coordinator %s%s" % (__version__, " @ " + c if c else "")


def parse_predictions(spec):
    """FILE (JSON object or lines id=verdict) or inline id=verdict,id=verdict; keys: control id, row:N, or *."""
    if not spec:
        return {}
    if os.path.isfile(spec):
        txt = pathlib.Path(spec).read_text()
        if txt.lstrip().startswith("{"):
            return {k: str(v) for k, v in json.loads(txt).items() if not k.startswith("_")}
        items = [ln.split("#")[0].strip() for ln in txt.splitlines()]
    else:
        items = spec.split(",")
    out = {}
    for it in filter(None, items):
        k, sep, v = it.partition("=")
        if not sep:
            raise ValueError("prediction %r: expected id=verdict" % it)
        out[k.strip()] = v.strip()
    return out


def _predicted(r, preds):
    if r["control"] in preds:
        return preds[r["control"]]
    for k, v in preds.items():
        if k.startswith("row:") and int(k[4:]) in r["rows"]:
            return v
    return preds.get("*")


def rows_of(results, preds):
    """one dict per control: id, rows, world, verdict, witness, prediction, hit (None without a prediction)."""
    out = []
    for r in results:
        p = _predicted(r, preds)
        out.append({"control": r["control"], "rows": r["rows"], "name": registry.get(r["control"]).name,
                    "world": registry.get(r["control"]).world.map.name, "verdict": r["verdict"], "mode": r["mode"],
                    "counts": {k: v for k, v in r["counts"].items() if k != "table"},
                    "witness": r["witness"] or r["note"] or "", "prediction": p,
                    "hit": None if p is None else p == r["verdict"]})
    return out


def ordered(rows):
    """misses first (the facts are there), then the rest in registry order."""
    return sorted(rows, key=lambda r: 0 if r["hit"] is False else 1)


def reading(rows):
    by = {}
    for r in rows:
        by.setdefault(r["verdict"], []).append(r)
    out = []
    transfer = [r for r in rows if 1 in r["rows"]]
    if any(r["verdict"] == "blind" for r in transfer) and not any(r["verdict"] == "breaks" for r in transfer):
        out.append("blind on world-transfer rows: this mechanism holds for labels other than reaching 1; "
                   "its content must come from elsewhere.")
    elif by.get("blind"):
        out.append("blind on %s: the mechanics go through where the conclusion is false, so they cannot be what "
                   "proves it." % ", ".join(r["control"] for r in by["blind"]))
    base = [r for r in by.get("breaks", []) if r["control"] == "collatz"]
    if base:
        out.append("the baseline (3x+1 itself) breaks: check the input before reading anything else.")
    br = [r["control"] for r in by.get("breaks", []) if r["control"] != "collatz"]
    if br:
        out.append("breaks on %s: the candidate's own mechanics fail there (these controls have teeth)." % ", ".join(br))
    if by.get("sees"):
        out.append("sees on %s: the stated bound itself predicts failures there." % ", ".join(
            r["control"] for r in by["sees"]))
    if not out:
        out.append("holds everywhere sampled: no control rejected it (a sample, not a proof).")
    return " ".join(out)


def _hits(rows):
    pr = [r for r in rows if r["hit"] is not None]
    return sum(r["hit"] for r in pr), len(pr)


def render_text(rows):
    rows = ordered(rows)
    pred = any(r["hit"] is not None for r in rows)
    out = []
    for r in rows:
        line = "%-10s %-9s %-14s %-7s" % (r["control"], ",".join(map(str, r["rows"])), r["world"], r["verdict"])
        if pred:
            line += " %-16s" % ("-" if r["hit"] is None else "%s (%s)" % (r["prediction"], "hit" if r["hit"] else "MISS"))
        out.append((line + " " + r["witness"]).rstrip())
    head = "%-10s %-9s %-14s %-7s" % ("control", "row", "world", "verdict") + (" %-16s" % "predicted" if pred else "") + " first witness"
    out.insert(0, head)
    if pred:
        h, n = _hits(rows)
        out.append("predictions: %d of %d hit%s" % (h, n, "; misses listed first" if h < n else ""))
    return "\n".join(out)


def render_md(rows, name, kind):
    rows = ordered(rows)
    pred = any(r["hit"] is not None for r in rows)
    L = ["**Cheap-test controls: %s (%s)**" % (name, kind), "",
         "| control | CONTROLS.md row | world | verdict |" + (" predicted |" if pred else "") + " first witness |",
         "|---|---|---|---|" + ("---|" if pred else "") + "---|"]
    for r in rows:
        p = (" %s |" % ("-" if r["hit"] is None else "%s (%s)" % (r["prediction"], "hit" if r["hit"] else "miss"))) if pred else ""
        L.append("| %s | %s | %s | %s |%s %s |" % (r["control"], ",".join(map(str, r["rows"])), r["world"],
                                                  r["verdict"], p, (r["witness"] or "").replace("|", "/")))
    if pred:
        h, n = _hits(rows)
        L += ["", "Predictions: %d of %d hit (misses first)." % (h, n)]
    L += ["", "Reading: " + reading(rows), "",
          "Tool: %s, `principia controls check --kind %s`. A control result about a candidate is not a theorem "
          "about Collatz." % (version(), kind)]
    return "\n".join(L)


def render_json(rows, name, kind, inp, cmd):
    """cells in the shape of work/matrix/matrix.json (row, col, state, basis, evidence, comment)."""
    cells = []
    for r in ordered(rows):
        c = {"row": "r%d" % r["rows"][0] if r["rows"] else r["control"], "control": r["control"], "rows": r["rows"],
             "col": name, "state": r["verdict"], "basis": "run", "evidence": cmd,
             "comment": ("%s; %s" % (" ".join("%s=%s" % kv for kv in r["counts"].items()), r["witness"])).strip("; ")}
        if r["hit"] is not None:
            c.update(prediction=r["prediction"], hit="hit" if r["hit"] else "miss")
        cells.append(c)
    h, n = _hits(rows)
    return {"approach": name, "kind": kind, "input": inp, "tool": version(), "cells": cells,
            "hits": {"hit": h, "predicted": n}}


def check(a, run_all):
    """a: parsed args (kind, input, predict, name, ...); run_all(ctls, a) -> results (cli._run_all)."""
    preds = parse_predictions(a.predict)
    res = run_all(registry.select_worlds(getattr(a, "worlds", None)), a)
    rows = rows_of(res, preds)
    name = a.name or os.path.basename(a.input)
    if a.json:
        cmd = "principia controls check --kind %s --input %s" % (a.kind, a.input)
        return json.dumps(render_json(rows, name, a.kind, a.input, cmd), indent=1)
    if a.md:
        return render_md(rows, name, a.kind)
    return render_text(rows)
