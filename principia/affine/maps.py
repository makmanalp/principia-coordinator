"""Step maps for `principia affine`: any periodically linear ("generalised Collatz") map.

A map is a modulus m and, for every residue r mod m, a branch (a, b, c): for n = r mod m, T(n) = (a n + b) / c.
Config table (TOML/JSON):

    [map]                                   # default when absent: preset = "collatz" (3x+1 shortcut)
    preset = "3x+d"                         # collatz | 3x+d (d odd) | 5x+1 | ouroboros | matthews-example | planted3
    d = 5                                   # (planted3 takes k: T(n) = 2n when 3^k | n, the 3x+1 shortcut otherwise)
    # or explicit:
    # modulus = 2
    # branches = [{r = 0, a = 1, b = 0, c = 2}, {r = 1, a = 3, b = 1, c = 2}]

`spec()` resolves either form to the canonical dict recorded in manifests (always explicit, so a verifier needs no
preset table).  Validation: one branch per residue 0..m-1; a, c >= 1; c | a r + b (the branch is integral on its
class) and c | a m (so it stays integral along the whole class r + m Z).  Exact integers throughout.
Design reference: work/control-divergent/ctl.py (Dingus47); own code.
"""
from __future__ import annotations

from math import gcd


class MapError(ValueError):
    pass


def _int(v, what):
    if type(v) is not int:
        raise MapError("map: %s must be an integer, got %r" % (what, v))
    return v


def validate(m, branches):
    """branches: {r: (a, b, c)} for r in range(m).  Raises MapError."""
    _int(m, "modulus")
    if m < 1:
        raise MapError("map: modulus must be >= 1")
    if sorted(branches) != list(range(m)):
        raise MapError("map: need exactly one branch for each residue 0..%d" % (m - 1))
    for r, (a, b, c) in sorted(branches.items()):
        for v, w in ((a, "a"), (b, "b"), (c, "c")):
            _int(v, "branch r=%d %s" % (r, w))
        if a < 1 or c < 1:
            raise MapError("map: branch r=%d needs a >= 1 and c >= 1" % r)
        if (a * r + b) % c:
            raise MapError("map: branch r=%d is not integral on its class: %d does not divide %d*%d+%d" % (r, c, a, r, b))
        if (a * m) % c:
            raise MapError("map: branch r=%d is not integral along r + %d Z: %d does not divide %d*%d" % (r, m, c, a, m))
    return branches


class Map:
    def __init__(self, name, m, branches):
        self.name, self.m = name, m
        self.br = validate(m, {r: tuple(v) for r, v in branches.items()})
        self.primes = [p for p in range(2, m + 1) if m % p == 0 and all(p % q for q in range(2, p))]
        # forced[(g, x mod g)] = branch if every residue x + g Z mod m has the same branch, else None   (g | m)
        self.forced = {}
        for g in range(1, m + 1):
            if m % g:
                continue
            for x in range(g):
                s = {self.br[(x + g * k) % m] for k in range(m // g)}
                self.forced[(g, x)] = s.pop() if len(s) == 1 else None

    def step(self, n):
        """T on an integer (exact; integrality is asserted)."""
        a, b, c = self.br[n % self.m]
        q, rem = divmod(a * n + b, c)
        if rem:
            raise MapError("map: non-integral step at %d" % n)
        return q

    def spec(self):
        return {"name": self.name, "modulus": self.m,
                "branches": [{"r": r, "a": a, "b": b, "c": c} for r, (a, b, c) in sorted(self.br.items())]}

    def is_collatz(self):
        return self.m == 2 and self.br == {0: (1, 0, 2), 1: (3, 1, 2)}


def _shortcut(q, d=1):
    return {0: (1, 0, 2), 1: (q, d, 2)}


def _ouro():
    return 10, {r: ((1, 0, 2) if r % 2 == 0 else (r, 1, 2)) for r in range(10)}


def _planted3(k):
    """3x+1 with a planted divergent class (CONTROLS row 4): T(n) = 2n when 3^k | n, the shortcut map otherwise."""
    Q = 3 ** k
    return 2 * Q, {r: ((2, 0, 1) if r % Q == 0 else ((1, 0, 2) if r % 2 == 0 else (3, 1, 2))) for r in range(2 * Q)}


PRESETS = {
    "collatz": lambda p: ("collatz", 2, _shortcut(3)),
    "3x+d": lambda p: ("3x+%d" % p.get("d", 1), 2, _shortcut(3, p.get("d", 1))),
    "5x+1": lambda p: ("5x+1", 2, _shortcut(5)),
    "ouroboros": lambda p: ("ouroboros",) + _ouro(),
    "matthews-example": lambda p: ("matthews-example", 3, {0: (2, 0, 1), 1: (7, 2, 3), 2: (1, -2, 3)}),
    "planted3": lambda p: ("planted3^%d" % p.get("k", 1),) + _planted3(p.get("k", 1)),
}
PARAMS = {"3x+d": {"d"}, "planted3": {"k"}}  # integer parameters each preset accepts


def from_config(d=None):
    """build a Map from a config [map] table (None -> collatz)."""
    d = dict(d or {})
    if "branches" in d or "modulus" in d:
        if "preset" in d:
            raise MapError("map: give a preset or modulus+branches, not both")
        if "branches" not in d or "modulus" not in d:
            raise MapError("map: modulus and branches go together")
        br = {}
        for e in d["branches"]:
            if not isinstance(e, dict) or set(e) != {"r", "a", "b", "c"}:
                raise MapError("map: a branch is {r, a, b, c}, got %r" % (e,))
            r = _int(e["r"], "r")
            if r in br:
                raise MapError("map: duplicate branch for residue %d" % r)
            br[r] = (e["a"], e["b"], e["c"])
        return Map(str(d.get("name", "custom")), d["modulus"], br)
    pre = d.pop("preset", "collatz")
    if pre not in PRESETS:
        raise MapError("map: unknown preset %r (have %s)" % (pre, ", ".join(sorted(PRESETS))))
    extra = set(d) - {"name"} - PARAMS.get(pre, set())
    if extra:
        raise MapError("map: unexpected keys %s for preset %s" % (sorted(extra), pre))
    for key in PARAMS.get(pre, ()):
        if key in d:
            _int(d[key], key)
    if pre == "planted3" and not 1 <= d.get("k", 1) <= 6:
        raise MapError("map: planted3 needs 1 <= k <= 6")
    name, m, br = PRESETS[pre](d)
    return Map(name, m, br)


def from_spec(spec):
    """the explicit dict a manifest carries (strict; used by the verifier)."""
    if not isinstance(spec, dict) or set(spec) != {"name", "modulus", "branches"}:
        raise MapError("map spec needs exactly name, modulus, branches")
    return from_config({"name": spec["name"], "modulus": spec["modulus"], "branches": spec["branches"]})


def forced_orbit(mp, X, Y, cap=300):
    """the forced images T^i(X + Y t) = X_i + Y_i t, i = 0.., while the branch is the same for every t.
    Returns (orbit, runaway): runaway True when `cap` steps stay forced (no digit consumed)."""
    out = [(X, Y)]
    m, forced = mp.m, mp.forced
    while len(out) <= cap:
        br = forced[(gcd(Y, m), X % gcd(Y, m))]
        if br is None:
            return out, False
        a, b, c = br
        X, r1 = divmod(a * X + b, c)
        Y, r2 = divmod(a * Y, c)
        if r1 or r2:
            raise MapError("map: non-integral forced step")
        out.append((X, Y))
    return out, True
