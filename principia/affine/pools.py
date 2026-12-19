"""Helper pools with receipts, and the pluggable price (Fit) interface.

A *helper* for a buyer family B(t) = A + S t is a form f(t) = X + Y t that, for every t >= 0, is a ticket the price
plug-in accepts below the buyer.  Each helper carries a *receipt*: the catalogue class it belongs to (Interior class
x mod y, or Direct gate x + y u), so its LowDonors can be looked up rather than re-proved.

Prices are plug-ins (`Price` subclasses registered by name; never hard-coded): `shield` and `unmarked` (the Low-2304
test with budget 2^30 B; same formula, different premise), `low2304` (fully parameterised: low residue/modulus, Raised
classes, budget exponent), `any` (tests only).  A config may also name `module:attr` for an outside class.

Pool generator: the "parallel helper" generator (DreamingOfClouds' factory, gen with dg = 0, umax = 99; credited in the
package README), written from its description: for every catalogue class, every smooth slope Y = y 2^u 3^w and every
centre c, take the class members X just below/above Y (a - c) / 3^k for each arm vertex a + 3^k t.  Own code
(Cannoli4), ported from work/sieve2k-pool/{lib,gen}.py (Dingus33).
"""
from __future__ import annotations

import gzip
import importlib
import os  # noqa: F401
import re
from math import gcd
from pathlib import Path

from .forms import T

DATA = Path(__file__).resolve().parent / "data"
CATALOGUE_TSV = DATA / "catalogue.tsv"

# ---------------------------------------------------------------- catalogue


def build_catalogue(lean_dir) -> dict:
    """{(x, y, start): receipt} from a ledger folder (Row314InteriorBooks*.lean, Row314JointInteriorCore.lean,
    Row314DirectSupport.lean).  Interior: start 0, receipt I:book:index:a:m.  Direct: start = gate constant."""
    D = Path(lean_dir)
    rd = lambda n: (D / ("Row314" + n + ".lean")).read_text()
    gate = r"⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩"
    books = {}
    for p in sorted(D.glob("Row314InteriorBooks*.lean")):
        for k, rhs in re.findall(r"def (\w+) : List Receipt := \[([^\n]+)", p.read_text()):
            books[k] = [(int(a), int(m)) for a, m, _c, _b in re.findall("⟨" + gate + ",", rhs)]
    valid = sorted(set(re.findall(r"(?:Path) : PathData (b\w+)", rd("JointInteriorCore"))))
    cat = {}
    for k in valid:
        for j, (a, m) in enumerate(books[k]):
            cat.setdefault((a % m, m, 0), "I:%s:%d:%d:%d" % (k, j, a, m))
    for i, a, m in re.findall(r"\| gate(\d+) \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)", rd("DirectSupport")):
        a, m = int(a), int(m)
        cat.setdefault((a % m, m, a), "D:gate%s:%s:%d:%d" % (i, i, a, m))
    return cat


def write_catalogue(cat: dict, path) -> None:
    with open(path, "w", newline="\n") as f:
        f.write("# x\ty\tstart\treceipt   (Interior: start 0; Direct gate: start = gate constant)\n")
        for (x, y, st), rec in sorted(cat.items()):
            f.write("%d\t%d\t%d\t%s\n" % (x, y, st, rec))


def load_catalogue(path=None) -> dict:
    """the catalogue snapshot shipped with the package (or another TSV, or a ledger folder)."""
    path = Path(path or CATALOGUE_TSV)
    if path.is_dir():
        return build_catalogue(path)
    cat = {}
    with open(path) as fh:
        for line in fh:
            if line.startswith("#") or not line.strip():
                continue
            x, y, st, rec = line.rstrip("\n").split("\t")
            cat[(int(x), int(y), int(st))] = rec
    return cat

# ---------------------------------------------------------------- prices (plug-ins)


class Price:
    """Fit test of a helper X + Y t (catalogue class cls) for the buyer A + S t, for EVERY t >= 0.
    Subclasses implement `fit` (return '' when accepted, else a short reason) and may implement `members`
    (the residue X must have: (r, m) meaning X = r mod m) for the generator."""
    name = "?"

    def __init__(self, **params):
        self.params = params

    def fit(self, A, S, X, Y, cls) -> str:
        raise NotImplementedError

    def members(self):
        return 0, 1

    def describe(self) -> str:
        return "%s %s" % (self.name, self.params or "")


def class_ok(X, Y, cls) -> bool:
    """X + Y t lies in the catalogue class (x mod y, start) for every t >= 0."""
    x, y, st = cls
    return Y % y == 0 and (X - x) % y == 0 and X >= st


class Low2304(Price):
    """X = low mod lowmod and lowmod | Y; never Raised ((X - h) mod gcd(Y, P) != 0 for each Raised class h mod P);
    in its catalogue class; budget 0 < X < 2^E A and 0 < Y <= 2^E S (so f(t) < 2^E B(t) for all t >= 0)."""
    name = "low2304"
    RAISED = ((1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184))

    def __init__(self, low=2098, lowmod=2304, raised=None, E=30, **kw):
        super().__init__(low=low, lowmod=lowmod, E=E, **kw)
        self.low, self.lowmod, self.E = low, lowmod, E
        self.raised = tuple(tuple(r) for r in raised) if raised is not None else self.RAISED

    def members(self):
        return self.low, self.lowmod

    def fit(self, A, S, X, Y, cls):
        if X % self.lowmod != self.low or Y % self.lowmod:
            return "low"
        if any((X - h) % gcd(Y, P) == 0 for h, P in self.raised):
            return "raised"
        if not class_ok(X, Y, cls):
            return "class"
        if not (0 < X < (A << self.E) and 0 < Y <= (S << self.E)):
            return "budget"
        return ""


class Shield(Low2304):
    """Shield buyer price old B = K 2^30 B (Lean premise: Ray40ChartClassSource.shield_price)."""
    name = "shield"


class Unmarked(Low2304):
    """unmarked buyer price old B = K 2^30 B (premise: anton's computation, not Lean)."""
    name = "unmarked"


class AnyPrice(Price):
    """accepts every helper in its class with X, Y > 0 (tests and experiments only: no price premise)."""
    name = "any"

    def fit(self, A, S, X, Y, cls):
        return "" if X > 0 and Y > 0 and class_ok(X, Y, cls) else "class"


PRICES = {c.name: c for c in (Low2304, Shield, Unmarked, AnyPrice)}


def get_price(spec) -> Price:
    """spec: a name, 'module:attr', or a dict {name: ..., **params}."""
    params = {}
    if isinstance(spec, dict):
        params = {k: v for k, v in spec.items() if k != "name"}
        spec = spec["name"]
    if spec in PRICES:
        return PRICES[spec](**params)
    if ":" in spec:
        mod, attr = spec.split(":", 1)
        return getattr(importlib.import_module(mod), attr)(**params)
    raise KeyError("unknown price plug-in %r (known: %s, or module:attr)" % (spec, ", ".join(sorted(PRICES))))

# ---------------------------------------------------------------- pools


def read_pool(path):
    """rows (X, Y, (x, y, start), receipt) from a pool TSV (optionally .gz, optionally a leading row index)."""
    op = gzip.open if str(path).endswith(".gz") else open
    out = []
    with op(path, "rt") as fh:
        for line in fh:
            w = line.rstrip("\n").split("\t")
            if line.startswith("#") or not w[0].isdigit():
                continue
            if len(w) == 7:
                w = w[1:]
            out.append((int(w[0]), int(w[1]), (int(w[2]), int(w[3]), int(w[4])), w[5]))
    return out


def write_pool(path, rows, header=""):
    with open(path, "w", newline="\n") as f:
        f.write("# %scolumns X Y class_x class_y class_start receipt\n" % (header + "; " if header else ""))
        for X, Y, cls, rec in rows:
            f.write("%d\t%d\t%d\t%d\t%d\t%s\n" % (X, Y, cls[0], cls[1], cls[2], rec))


def _crt(r1, m1, r2, m2):
    g = gcd(m1, m2)
    if (r1 - r2) % g:
        return None
    l = m1 // g * m2
    return (r1 + m1 * (((r2 - r1) // g * pow(m1 // g, -1, m2 // g)) % (m2 // g))) % l, l


def generate(A, S, price: Price, cat=None, centres=(0, 1, -1, -5, -17), near=(0, 1), E=None):
    """parallel-helper pool for B = A + S t: sorted rows (X, Y, cls, receipt), every row passing price.fit."""
    cat = cat if cat is not None else load_catalogue()
    E = E if E is not None else getattr(price, "E", 30)
    SB = S << E
    lr, lm = price.members()
    smooth = sorted(2 ** u * 3 ** w for u in range(SB.bit_length() + 1) for w in range(SB.bit_length())
                    if 2 ** u * 3 ** w <= SB)
    arm_forms = [T(A, S), T(9 * A - 1, 9 * S)]
    pool = {}
    for cls in sorted(cat):
        x, y, st = cls
        c = _crt(x, y, lr, lm)
        if c is None:
            continue
        R0, M = c
        for m in smooth:
            Y = y * m
            if Y > SB:
                break
            if Y % lm:
                continue
            for a, k in arm_forms:
                s3 = 3 ** k
                for ctr in centres:
                    q = (Y * (a - ctr) // s3 - R0) // M
                    for o in near:
                        X = R0 + M * (q + o)
                        if (X, Y) not in pool and price.fit(A, S, X, Y, cls) == "":
                            pool[(X, Y)] = cls
    return [(X, Y, cls, cat[cls]) for (X, Y), cls in sorted(pool.items())]


def filter_pool(A, S, rows, price: Price, cat=None, maxbits=None):
    """re-check every row for this target: returns (kept rows (dedup, input order), dropped-by-reason dict).
    A receipt class missing from the catalogue is fatal."""
    cat = cat if cat is not None else load_catalogue()
    keep, why, seen = [], {}, set()
    for X, Y, cls, rec in rows:
        if cls not in cat:
            raise ValueError("class not in catalogue: %r (%s)" % (cls, rec))
        r = price.fit(A, S, X, Y, cls)
        if not r and maxbits and (T(X, Y)[0] >= 1 << maxbits or T(9 * X - 1, 9 * Y)[0] >= 1 << maxbits):
            r = "maxbits"
        if not r and (X, Y) in seen:
            r = "duplicate"
        if r:
            why[r] = why.get(r, 0) + 1
            continue
        seen.add((X, Y))
        keep.append((X, Y, cls, rec))
    return keep, why
