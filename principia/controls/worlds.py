"""Worlds and labels for `principia controls`: a step map (principia/affine/maps.py) with optional pointwise plants,
and a fate label evaluated on exact integers (negative integers too; T is never applied to fractions here).

A World is
  * a residue-class Map (presets collatz, 3x+d, 5x+1, ouroboros, matthews-example, planted3), plus
  * `overrides` {n: T(n)} (e.g. the planted persistent minimum T(5) := 10), plus
  * `ray` m: T(m 2^a) = m 2^(a+1) for a >= 0 (the escape rays of CONTROLS.md, m = 5 or 20), plus
  * `swap_from` y0: the planted odd orbit y' = (3y+1)/2 if y = 3 mod 4, (3y-1)/2 if y = 1 mod 4, from y0; T is
    changed only at the points with y = 1 mod 4 (the sign of the 1 is flipped there), plus
  * `pow3_from` J: T(3^j) = 3^(j+1) for j >= J (the planted multiples-of-3 map of CONTROLS row 4).
`pure` is True when there are no plants, so forced orbits on residue classes are exact symbolic proofs.

Labels (the "fate" an argument is supposed to transport):
  cycle          the least element of the cycle the orbit falls into, "div" past |x| > 2^256 or 200000 steps
  visits:v       True when v lies on the orbit (path or cycle)
  mod:q          q | n (the exactly invariant label of row 14; ignores T)
  avoids:y       least cycle element, but "pending" if the orbit ever passes through y (the inverse tree of y is deleted)
  entrance:m     (cycle, e): e = the last odd value before the orbit first reaches m (None if it never does)
"""
from __future__ import annotations

from principia.affine import maps

DIV = "div"
PENDING = "pending"   # avoids:y label: the orbit passes through y, so the start never "arrives"


class World:
    CACHE_MAX = 1 << 19     # cycle_of memo entries kept (~50-100 MB); cleared when full, never grows past it

    def __init__(self, name, mp, overrides=None, pow3_from=None, scale=None, bits=256, max_steps=200000,
                 cache_max=None, ray=None, swap_from=None):
        self.name, self.map = name, mp
        self.overrides = dict(overrides or {})
        self.pow3_from = pow3_from
        self.scale = scale              # D for a 3x+D world (2-adic transfer x -> D x), else None
        self.bits, self.max_steps = bits, max_steps
        self.ray, self.swap_from = ray, swap_from
        self._swap = [swap_from] if swap_from else []   # planted orbit, grown on demand (strictly increasing)
        self._swap_set = set(self._swap)
        self.pure = not self.overrides and pow3_from is None and ray is None and swap_from is None
        self._cache = {}
        self.cache_max = self.CACHE_MAX if cache_max is None else cache_max

    def step(self, n):
        o = self.overrides.get(n)
        if o is not None:
            return o
        if self.pow3_from is not None and n >= 3 ** self.pow3_from and _is_pow3(n):
            return 3 * n
        if self.ray is not None and _on_ray(n, self.ray):
            return 2 * n
        if self.swap_from is not None and n % 4 == 1 and self._on_swap(n):
            return (3 * n - 1) // 2
        return self.map.step(n)

    def _on_swap(self, n: int) -> bool:
        while self._swap[-1] < n:
            y = self._swap[-1]
            z = (3 * y + 1) // 2 if y % 4 == 3 else (3 * y - 1) // 2
            self._swap.append(z)
            self._swap_set.add(z)
        return n in self._swap_set

    def iterate(self, n, k):
        for _ in range(k):
            n = self.step(n)
        return n

    def orbit(self, n):
        """(path, cycle): path = the values before the cycle, cycle = the cycle (None on divergence)."""
        seen, path, lim = {}, [], 1 << self.bits
        x = n
        while x not in seen:
            if len(path) >= self.max_steps or abs(x) > lim:
                return path, None
            seen[x] = len(path)
            path.append(x)
            x = self.step(x)
        i = seen[x]
        return path[:i], path[i:]

    def cycle_of(self, n):
        """least element of the cycle reached (cached along the whole path), DIV on divergence."""
        c = self._cache
        if n in c:
            return c[n]
        if len(c) > self.cache_max:                 # bounded memo: drop it all (cheap, keeps the peak flat)
            c.clear()
        path, x, seen, lim = [], n, set(), 1 << self.bits
        while x not in c and x not in seen:
            if len(path) >= self.max_steps or abs(x) > lim:
                r = DIV
                break
            seen.add(x)
            path.append(x)
            x = self.step(x)
        else:
            if x in c:
                r = c[x]
            else:                                   # closed a new cycle at x
                cyc, y = [x], self.step(x)
                while y != x:
                    cyc.append(y)
                    y = self.step(y)
                r = min(cyc)
        for p in path:
            c[p] = r
        return r


def _is_pow3(n):
    while n % 3 == 0:
        n //= 3
    return n == 1


def _on_ray(n: int, m: int) -> bool:
    """n = m 2^a with a >= 0."""
    if n <= 0 or n % m:
        return False
    q = n // m
    return q & (q - 1) == 0


class Label:
    """fate(n) for one label kind; call `lab(world, n)`."""

    def __init__(self, spec="cycle"):
        self.spec = spec
        kind, _, arg = spec.partition(":")
        if kind not in ("cycle", "visits", "mod", "entrance", "avoids"):
            raise ValueError("label: unknown kind %r (cycle | visits:v | mod:q | entrance:m | avoids:y)" % spec)
        if kind != "cycle" and not arg.lstrip("-").isdigit():
            raise ValueError("label %s needs an integer argument" % kind)
        self.kind, self.arg = kind, (int(arg) if arg else None)
        self._memo = {}

    MEMO_MAX = 1 << 18

    def __call__(self, w, n):
        if self.kind == "cycle":
            return w.cycle_of(n)
        if self.kind == "mod":
            return n % self.arg == 0
        key = (id(w), n)
        if key in self._memo:
            return self._memo[key]
        if len(self._memo) > self.MEMO_MAX:
            self._memo.clear()
        path, cyc = w.orbit(n)
        full = path + (cyc or [])
        if self.kind == "visits":
            r = self.arg in full if cyc is not None else DIV
        elif self.kind == "avoids":                 # arrives without passing through y (tree of y deleted)
            r = PENDING if self.arg in full else (min(cyc) if cyc else DIV)
        else:                                       # entrance:m
            m, e = self.arg, None
            if m in full:
                for x in full[:full.index(m)]:
                    if x % 2:
                        e = x
            r = (min(cyc) if cyc else DIV, e)
        self._memo[key] = r
        return r


def make_world(spec):
    """spec: {"map": {...maps config...}, "overrides": {n: Tn}, "pow3_from": J, "ray": m, "swap_from": y0, "name": ...}."""
    mp = maps.from_config(spec.get("map"))
    ov = {int(k): int(v) for k, v in (spec.get("overrides") or {}).items()}
    d = None
    m = spec.get("map") or {}
    if m.get("preset", "collatz") in ("collatz", "3x+d") and not ov and all(
        spec.get(k) is None for k in ("pow3_from", "ray", "swap_from")):
        d = m.get("d", 1)
    return World(spec.get("name", mp.name), mp, ov, spec.get("pow3_from"), scale=d,
                 ray=spec.get("ray"), swap_from=spec.get("swap_from"))
