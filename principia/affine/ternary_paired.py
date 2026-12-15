"""Paired ("P") hops for the ternary forest (row (2,1) lines).

What a P hop is (PowerThreadTernary.paired, Row314FootCallerCheapCatalog.Paired, Row314FootData.CompanionBook):
    p : Paired f gs        a catalogue constructor: a form f = (f0, f1) and a book gs of caller gates (g0, g1)
    i                      an index into gs                 (the helper is a caller of this gate)
    w = (w0, w1)           a form in the leaf parameter t   (the inner parameter u = w0 + w1 t)
    ys, j                  a CompanionBook ys and an index j (the companion gate (c, s) = ys[j])
    ok : Aligned (sub f w) ys[j]:   (f0 + f1 w0) = c (mod s)  and  f1 w1 = 0 (mod s)
    hop form  x(t) = g0 + g1 u(t) = sub(gs[i], w) = (g0 + g1 w0, g1 w1),   plus clock k and direction (`back`).
The Floor duty of x is then the Foot of the companion book, so a P helper is priced exactly like a J helper (Fits: x = 2098
mod 2304, 2304 | slope, Avoids 9437184 6010930, x < 2^30 b, slope <= 2^30 S) but it lives on a REFINED class, derived here:
    x = g0 + g1 u with f0 + f1 u = c (mod s):   d = gcd(f1, s), solvable iff d | c - f0, then u = u* mod s/d, so
    x = g0 + g1 u* (mod g1 s/d), start g0.   The class does not depend on w (w only picks the leaf), so a pool only needs
    (g', y', start) as the catalogue class: `ternary.derive` / `priced` / `replay_leaf` then work unchanged.
Data: a snapshot of the books (data/paired.json.gz, built from the Lean text by `build_snapshot`).
"""
from __future__ import annotations

import gzip
import json
import os
import re
from math import gcd
from pathlib import Path

SNAP = Path(__file__).with_name("data") / "paired.json.gz"
_CACHE = {}


def build_snapshot(leandir, out=SNAP):
    """read Row314JointCheapData*, Row314FootData*, Row314FootCallerCheapCatalog from a folder of .lean files (text only)."""
    books = {}
    gate = re.compile(r"⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩")
    for fn in sorted(os.listdir(leandir)):
        if fn.startswith("Row314JointCheapData") or fn.startswith("Row314FootData0"):
            txt = open(os.path.join(leandir, fn), encoding="utf-8").read()
            for m in re.finditer(r"def (\w+) : List Gate := \[(.*?)\]\s*(?=\n|$)", txt, re.S):
                books[m.group(1)] = [(int(a), int(b)) for a, b in gate.findall(m.group(2))]
    cat = open(os.path.join(leandir, "Row314FootCallerCheapCatalog.lean"), encoding="utf-8").read()
    paired = {m.group(1): [int(m.group(2)), int(m.group(3)), books[m.group(4)]]
              for m in re.finditer(r"\| (of\w+) : Paired ⟨(\d+),(\d+)⟩ (book\w+)", cat)}
    fd = open(os.path.join(leandir, "Row314FootData.lean"), encoding="utf-8").read()
    comp = {m.group(1): books[m.group(2)] for m in re.finditer(r"\| (of\w+) : CompanionBook (\w+)", fd)}
    data = {"paired": paired, "comp": comp}
    with gzip.open(out, "wt", newline="\n") as f:
        json.dump(data, f, separators=(",", ":"))
    return data


def load(path=SNAP):
    key = str(path)
    if key not in _CACHE:
        with gzip.open(path, "rt") as f:
            _CACHE[key] = json.load(f)
    return _CACHE[key]


def refine(f, g, ys):
    """class (g', y', start) of the P helpers: caller gate g = (g0, g1) of Paired f, companion gate ys = (c, s).  None when
    f0 + f1 u = c (mod s) has no solution u."""
    f0, f1 = f
    g0, g1 = g
    c, s = ys
    d = gcd(f1, s)
    if (c - f0) % d:
        return None
    m = s // d
    u = ((c - f0) // d * pow(f1 // d, -1, m)) % m if m > 1 else 0
    return (g0 + g1 * u, g1 * m, g0)


def cls_of_src(src, data=None):
    """class of a P token named like extract.py's src 'of729_600[0]/of81_28[0]' (paired ctor [i] / companion ctor [j])."""
    d = data or load()
    a, b = src.split("/")
    pc, i = a[:-1].split("[")
    cc, j = b[:-1].split("[")
    f0, f1, gs = d["paired"][pc]
    return refine((f0, f1), tuple(gs[int(i)]), tuple(d["comp"][cc][int(j)]))


def all_classes(data=None, compat=2304):
    """every distinct refined class (g', y', start) compatible with x = 2098 mod 2304, as a sorted list."""
    d = data or load()
    out = set()
    for ct, (f0, f1, gs) in d["paired"].items():
        for g in gs:
            for ys_book in d["comp"].values():
                for ys in ys_book:
                    c = refine((f0, f1), g, ys)
                    if c is not None and (c[0] - 2098) % gcd(c[1], compat) == 0:
                        out.add(c)
    return sorted(out)
