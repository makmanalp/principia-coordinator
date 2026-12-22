"""The control registry: one entry per computable row of docs/CONTROLS.md (plus the 3x+1 baseline).

Each entry: id, name, CONTROLS.md rows, world spec (map preset + plants), default label, the reference start whose
fate is the "conclusion" (every positive start shares it; false in every control but the baseline), and known
facts (cycles, persistent minima, entrances) that tests/test_controls.py replays.  Rows that are not a step map
are in MANUAL (with the reason) or have a dedicated check in principia/controls/checks.py.
"""
from __future__ import annotations

import re
from math import gcd

from .worlds import Label, make_world


def _w(d):
    return {"map": {"preset": "3x+d", "d": d}}


# id, name, rows, world, label, facts
_ENTRIES = [
    ("collatz", "3x+1 itself (baseline: every check should say holds)", [0], {"map": {"preset": "collatz"}}, "cycle",
     {"cycles": [1]}),
    ("w-1", "3x-1 (= 3x+1 reflected by x -> -x)", [1, 12, 16], _w(-1), "cycle", {"cycles": [1, 5, 17]}),
    ("w5", "3x+5", [1, 2, 12, 18], _w(5), "cycle", {"cycles": [1, 5, 19, 23, 187, 347]}),
    ("w-5", "3x-5", [1], _w(-5), "cycle", {}),
    ("w7", "3x+7, every cycle balanced", [1, 15, 17], _w(7), "cycle", {"cycles": [5, 7]}),
    ("w-7", "3x-7", [1], _w(-7), "cycle", {}),
    ("w11", "3x+11", [1], _w(11), "cycle", {}),
    ("w-11", "3x-11", [1], _w(-11), "cycle", {}),
    ("w13", "3x+13", [1], _w(13), "cycle", {"cycles": [1, 13, 131, 211, 251, 259]}),
    ("w-13", "3x-13", [1], _w(-13), "cycle", {}),
    ("w31", "3x+31 (J-average < 1)", [1, 17], _w(31), "cycle", {}),
    ("w37", "3x+37, every cycle balanced", [1, 17], _w(37), "cycle", {}),
    ("w233", "3x+233 (many cycles)", [1], _w(233), "cycle", {}),
    ("w269", "3x+269 (many cycles)", [1], _w(269), "cycle", {}),
    ("w-139", "3x-139 (many cycles)", [1], _w(-139), "cycle", {}),
    ("5x+1", "5x+1 (positive drift, divergent orbits)", [5], {"map": {"preset": "5x+1"}}, "cycle", {"cycles": [1, 13, 17]}),
    ("matthews", "Matthews-type mod-3 map 2x | (7x+2)/3 | (x-2)/3", [6], {"map": {"preset": "matthews-example"}},
     "cycle", {}),
    ("ouroboros", "Hughes' ouroboros map (second cycle, near-zero drift)", [7], {"map": {"preset": "ouroboros"}},
     "cycle", {}),
    ("planted3", "planted divergent class: T(n) = 2n when 3 | n", [4, 11], {"map": {"preset": "planted3", "k": 1}},
     "cycle", {}),
    ("planted3pow", "planted powers of 3: T(3^j) = 3^(j+1) for j >= 2", [4, 11],
     {"map": {"preset": "collatz"}, "pow3_from": 2}, "cycle", {}),
    ("plant5", "planted persistent minimum T(5) := 10 (reach-1 = never visits 5)", [13, 19],
     {"map": {"preset": "collatz"}, "overrides": {5: 10}}, "cycle", {"least_failed_buyer_82_mod_1152": 2386}),
    ("ray5", "escape ray at 5: T(5*2^a) := 5*2^(a+1); Pred(5), Pred(85) both positive density", [4],
     {"map": {"preset": "collatz"}, "ray": 5}, "cycle", {"cycles": [1]}),
    ("ray20", "escape ray at 20: T(20*2^a) := 20*2^(a+1); plant5's labels on the line, T unchanged at every odd n",
     [4], {"map": {"preset": "collatz"}, "ray": 20}, "cycle", {"cycles": [1]}),
    ("swap", "planted odd orbit from 7 with the +1 flipped at its points 1 mod 4 (positive density of reaching: Hoped)",
     [4], {"map": {"preset": "collatz"}, "swap_from": 7}, "cycle", {"cycles": [1]}),
    ("visits5", "wrong-target label: f5 = [orbit visits 5] under 3x+1", [13], {"map": {"preset": "collatz"}},
     "visits:5", {}),
    ("planted341", "planted unit: inverse edge at y=341=(4^j-1)/3 deleted, tree of 341 'pending' (arrives at 1 without passing 341)",
     [23], {"map": {"preset": "collatz"}}, "avoids:341", {"pending_roots": [341, 682]}),
    ("mod5-w5", "periodic invariant label 5 | n in 3x+5", [14], _w(5), "mod:5", {}),
    ("pm17-w-1", "3x-1 persistent minimum 17 (entrances 23, 91)", [19], _w(-1), "entrance:17", {"entrances": [23, 91]}),
    ("pm5-w-1", "3x-1 persistent minimum 5 (entrances 107, 427)", [19], _w(-1), "entrance:5", {"entrances": [107, 427]}),
    ("pm23-w5", "3x+5 persistent minimum 23 (entrances 29, 121)", [19], _w(5), "entrance:23", {"entrances": [29, 121]}),
    # row 50: 3x+1 on fractions n/1091.  Starts prime to d only; `floor` = every such start <= floor reaches the
    # cycle of 1 (least element 11); the d=1 pair `transport_pair` = (n, 3n+2) is run as `pair` = (n, 3n+2d), never copied by shape.
    ("w1091", "3x+1091, n prime to 1091 (3x+1 on n/1091; second cycle at 77213)", [1, 50], _w(1091), "cycle",
     {"cycles": [11], "prime_to": 1091, "floor": 15 * 1091, "transport_pair": [[1, 0], [3, 2]],
      "pair": [[1, 0], [3, 2 * 1091]]}),
]

MANUAL = {  # row -> reason it has no automatic control
    2: "(1/5)Z refinement = the scaled mode of w5 (`--mode scaled`); a cycle-side estimate itself needs its own code",
    3: "dedicated check: `./p controls cycle WORD [--d D]` (rational cycle x* = dP/(2^A - 3^n) and its integrality)",
    8: "Tao / GGM are literature statements (density only, world-blind); cite, nothing to compute",
    9: "the 2-adic point -1 / thread points need the ray and forest: `./p affine contacts`, work/gate-minus1/",
    10: "definite vs indefinite forms: paper geometry, no integers to replay",
    11: "angular / L1 thresholds: use `--kind density` on planted3 / planted3pow (failure-set growth)",
}


class Control:
    def __init__(self, cid, name, rows, world, label, facts):
        self.id, self.name, self.rows, self.world_spec, self.label_spec, self.facts = cid, name, rows, world, label, facts
        self._world = None

    @property
    def world(self):
        if self._world is None:
            self._world = make_world(dict(self.world_spec, name=self.id))
        return self._world

    def admits(self, n: int) -> bool:
        """is n one of this control's starts?  (facts["prime_to"]: gcd(n, q) = 1; every n otherwise)"""
        return gcd(n, self.facts.get("prime_to", 1)) == 1

    def label(self, spec=None):
        return Label(spec or self.label_spec)

    @property
    def scalable(self):
        """3x+D worlds transfer 2-adic identities verbatim along x -> D x."""
        return self.world.scale is not None and self.world.scale != 1


CONTROLS = {e[0]: Control(*e) for e in _ENTRIES}


def check_d(d):
    """d of a 3x+d world: odd and prime to 3 (negative allowed); ValueError otherwise."""
    if not isinstance(d, int) or d % 2 == 0 or d % 3 == 0:
        raise ValueError("world d=%r: d must be an odd integer prime to 3 (e.g. -13,-11,-7,-5,-1,1,5,7,11,13)" % (d,))
    return d


def world_control(d):
    """the 3x+d control `w<d>`, built on demand for any valid d (d=1 is the `collatz` baseline)."""
    d = check_d(d)
    if d == 1:
        return CONTROLS["collatz"]
    cid = "w%d" % d
    if cid not in CONTROLS:
        CONTROLS[cid] = Control(cid, "3x%+d (on demand)" % d, [1], _w(d), "cycle", {})
    return CONTROLS[cid]


def get(cid):
    m = re.fullmatch(r"w(-?\d+)", cid)
    if cid not in CONTROLS and m:
        return world_control(int(m.group(1)))
    if cid not in CONTROLS:
        raise KeyError("unknown control %r (see `./p controls list`)" % cid)
    return CONTROLS[cid]


def select(spec):
    """'all', one id, or a comma list; 'row:N' picks every control on CONTROLS.md row N."""
    if spec == "all":
        return list(CONTROLS.values())
    out = []
    for part in spec.split(","):
        if part.startswith("row:"):
            out += [c for c in CONTROLS.values() if int(part[4:]) in c.rows]
        else:
            out.append(get(part))
    return out


def select_worlds(spec):
    """--worlds "-13,-11,...,13[,5x+1]": every control that is not a plain 3x+d world (planted, labels, 5x+1
    unless listed...) plus exactly the listed worlds.  d must be odd and prime to 3; '5x+1' adds that control.
    None -> every registered control."""
    if not spec:
        return list(CONTROLS.values())
    keep = [c for c in CONTROLS.values() if not re.fullmatch(r"w-?\d+|collatz|5x\+1", c.id)]
    out = []
    for tok in (t.strip() for t in spec.split(",") if t.strip()):
        if tok in ("5x+1", "5x"):
            out.append(CONTROLS["5x+1"])
            continue
        try:
            d = int(tok)
        except ValueError:
            raise ValueError("--worlds: %r is not an integer d (or 5x+1)" % tok)
        out.append(world_control(d))
    if not out:
        raise ValueError("--worlds: empty list")
    return out + keep
