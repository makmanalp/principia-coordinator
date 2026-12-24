"""Strict calculus of S46 in the worlds 3x+d: corner, six budgets, least omission (stdlib, exact integers).

Usage: python3 -I engine.py UMAX LIMIT d [d ...]      (Dingus203, think-69f4ac146c97)

Reuses work/d202-s46/worlds.py (Dingus202) by import for the world step, the cycle-minimum class label,
the door index formulas and the scaled cofactors A_d, B_d, C_d.  New here: everything after the cut level.

World d: x -> x/2 (even), (3x+d)/2 (odd), on positive integers prime to d (the others are isolated
scaled copies of smaller worlds and are left out; worlds.py leaves out the multiples of d).  Transport of the landed definitions:
  comparisons   left(u): A(u)~B(u), turn(u): A(u)~B(2u), right(u): B(u)~C(u)      (worlds.py, joins.py)
  T             8 left, 8 turn, 36864 factor right on door indices                  (PowerTradedRank.charged)
  V             PROXY: grade on doors (8 left, 8 turn, 9 right); the real PowerDoorOrder.rank is a
                noncomputable tower (PowerFamilyOrder.Plan.rank over PowerDoorRank.stage) and is not built
  E             orbit classes joined by the T-earlier and V-earlier comparisons    (Funded)
  Reach k l     forward closure of {class of 1, class of a} under  9x -> 27x (x odd <= k),
                27z -> 9z (z odd <= l)                                              (PowerTwinPrice.Reach)
  six rules     c -> 3c (up), 3c -> c (down) for c = 3d mod 4, index v = (9c+d)/4, zone by the number of
                factors 3 in c: 0 low, 1 middle, >=2 top                            (PowerAdjacentRules.adjacent)
  Walk_t        Reach (x-1) (z-1) plus the six rules at indices v < t(slot)         (PowerAdjacentRoom.Walk)
Computed per T-active left door and admissible sign (rejected arm y not E-joined to 1):
  corner (x,z) by the recipe of PowerTwinPrice.corner; coordinatewise maximal avoiding budgets t (greedy,
  all 720 slot orders); m = least n with Walk_t(n,y); mu = least member of the E-class of y;
  m_a = least n without Walk_t(a,n).  'faithful' = finite budgets, m_a = m and m = least reverse core
  (the analogues of Anchor.earlier and Positions.mark, which rest on 3x+1 tower lemmas and need not transport).
Checks:  C1 corner fields (out, add_up, add_down, diagonal = min);  C2 entry lemma mu <= 27 min(x,z), with
the witness of the form 27x' or 9z';  C3 m <= mu;  reported: whether m < mu, and whether m_a = m.
Negative control (flag --control): C2 with 27 replaced by 9 must fail somewhere.
"""
import contextlib
import io
import itertools
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "d202-s46"))
_argv = sys.argv
sys.argv = ["worlds.py", "1", "5"]
with contextlib.redirect_stdout(io.StringIO()):
    import worlds  # noqa: E402  (Dingus202's module; runs a trivial main at import)
sys.argv = _argv

INF = 10**30
SLOTS = [(zn, up) for zn in (0, 1, 2) for up in (True, False)]


class World:
    def __init__(self, d: int, umax: int, limit: int) -> None:
        self.d, self.umax, self.limit = d, umax, limit
        worlds.D = d
        worlds.CYC.clear()
        self.memo: dict[int, int] = {}

    def cls(self, n: int) -> int:
        """orbit class label (cycle minimum); own cycle detection, memo for n < 4e6.
        Agrees with worlds.cls (checked in selftest) but does not assume a cycle point below 65536."""
        path: list[int] = []
        seen: set[int] = set()
        x = n
        while x not in self.memo and x not in seen:
            seen.add(x)
            path.append(x)
            x = x // 2 if x % 2 == 0 else (3 * x + self.d) // 2
        lab = self.memo[x] if x in self.memo else min(path[path.index(x):])
        for p in path:
            if p < 4_000_000:
                self.memo[p] = lab
        return lab

    def doors(self) -> list[tuple[int, int, str, int, int, int]]:
        """(T, V, name, u, class of the d-arm, class of the (9d-)-arm), as in worlds.py main."""
        e = []
        w = worlds
        for u in range(1, self.umax + 1):
            e.append((8 * w.left(u), 8 * w.left(u), "left", u, self.cls(w.B(u)), self.cls(w.A(u))))
            if 9 * u < 4 * self.umax:
                e.append((8 * w.turn(u), 8 * w.turn(u), "turn", u, self.cls(w.B(2 * u)), self.cls(w.A(u))))
            if 4608 * w.factor(u) * u <= self.umax * 40000:
                e.append((36864 * w.factor(u) * w.right(u), 9 * w.right(u), "right", u,
                          self.cls(w.C(u)), self.cls(w.B(u))))
        return e


def closure(start: set[int], edges: set[tuple[int, int]]) -> set[int]:
    r = set(start)
    ch = True
    while ch:
        ch = False
        for s, t in edges:
            if s in r and t not in r:
                r.add(t)
                ch = True
    return r


def analyse(W: World, control: bool) -> list[str]:
    d = W.d
    out: list[str] = []
    edges = W.doors()
    tmax = 8 * worlds.left(W.umax)
    Ts = sorted(e for e in edges if e[0] <= tmax)
    Vs = sorted(edges, key=lambda e: (e[1], e[0]))
    uf = worlds.UF()
    tact = [e for e in Ts if uf.union(e[4], e[5])]
    stats = dict(doors=0, signs=0, c1=0, c2=0, c3=0, drop=0, faithful=0, faithful_drop=0, ctl=0, unbounded=0)
    for e in tact:
        T, _, name, u, cd, c9 = e
        f = worlds.UF()
        for g in Ts:
            if g[0] < T:
                f.union(g[4], g[5])
        h = worlds.UF()
        h.p = dict(f.p)
        link = None
        for g in Vs:
            before = dict(h.p)
            h.union(g[4], g[5])
            if h.find(cd) == h.find(c9):
                link, h.p = g, before
                break
        assert link is not None
        E = lambda n: h.find(W.cls(n))  # noqa: E731
        base = E(1)
        stats["doors"] += 1
        # rule instances -> least index per ordered pair of E-classes
        upmin: dict[tuple[int, int], int] = {}
        dnmin: dict[tuple[int, int], int] = {}
        six: dict[tuple[int, bool], dict[tuple[int, int], int]] = {s: {} for s in SLOTS}
        for x in range(1, W.limit, 2):
            if math.gcd(x, d) != 1:
                continue
            p, q = E(9 * x), E(27 * x)
            if p != q:
                upmin.setdefault((p, q), x)
                dnmin.setdefault((q, p), x)
        for c in range(1, W.limit):
            if c % 4 != (3 * d) % 4 or math.gcd(c, d) != 1:
                continue
            v = (9 * c + d) // 4
            zn = 0 if c % 3 else (1 if c % 9 else 2)
            p, q = E(c), E(3 * c)
            if p != q:
                six[(zn, True)].setdefault((p, q), v)
                six[(zn, False)].setdefault((q, p), v)
        emin: dict[int, int] = {}
        n = 0
        while n < 200000:
            n += 1
            if math.gcd(n, d) == 1:
                emin.setdefault(E(n), n)
        for a_cls, y_cls, sign in ((c9, cd, "y=d (B-arm)"), (cd, c9, "y=9d- (A-arm)")):
            a, y = h.find(a_cls), h.find(y_cls)
            if y == base:
                continue
            stats["signs"] += 1

            def reach(k: int, l: int) -> set[int]:
                ed = {pq for pq, i in upmin.items() if i <= k} | {pq for pq, i in dnmin.items() if i <= l}
                return closure({base, a}, ed)

            cand = sorted(set(upmin.values()) | set(dnmin.values()))
            if y in reach(0, 0) or y not in reach(INF, INF):
                out.append(f"  {name}({u}) {sign}: y reached at price 0 or never within LIMIT; skipped")
                continue
            i = next(k for k in cand if y in reach(k, k))
            x = next(k for k in cand if y in reach(k, i - 1))
            z = next(k for k in cand + [INF] if y in reach(x - 1, k))
            ok1 = (y not in reach(x - 1, z - 1) and y in reach(x, z - 1) and y in reach(x - 1, z)
                   and min(x, z) == i and y in reach(i, i) and y not in reach(i - 1, i - 1) and x != z)
            stats["c1"] += not ok1
            # entry lemma: a member of the E-class of y of the form 27x' or 9z' with x', z' <= min(x,z)
            wit = [27 * k for k in range(1, i + 1, 2) if math.gcd(k, d) == 1 and E(27 * k) == y and E(9 * k) != y]
            wit += [9 * k for k in range(1, i + 1, 2) if math.gcd(k, d) == 1 and E(9 * k) == y and E(27 * k) != y]
            mu = emin.get(y, INF)
            ok2 = bool(wit) and mu <= min(wit) <= 27 * i
            stats["c2"] += not ok2
            if control and not mu <= 9 * i:
                stats["ctl"] += 1
            base_edges = {pq for pq, k in upmin.items() if k <= x - 1} | {pq for pq, k in dnmin.items() if k <= z - 1}
            results = set()
            for order in itertools.permutations(SLOTS):
                t = {s: 0 for s in SLOTS}

                def lic() -> set[tuple[int, int]]:
                    ed = set(base_edges)
                    for s in SLOTS:
                        ed |= {pq for pq, v in six[s].items() if v < t[s]}
                    return ed

                for s in order:
                    t[s] = INF
                    for v in sorted(set(six[s].values())):
                        t[s] = v
                        ed = lic() | {pq for pq, w in six[s].items() if w <= v}
                        if y in closure({base, a}, ed):
                            break
                    else:
                        t[s] = INF
                results.add(tuple(t[s] for s in SLOTS))
            for tv in sorted(results):
                t = dict(zip(SLOTS, tv))
                ed = set(base_edges)
                for s in SLOTS:
                    ed |= {pq for pq, v in six[s].items() if v < t[s]}
                Wa = closure({base, a}, ed)
                bwd = {y}
                ch = True
                while ch:
                    ch = False
                    for s_, t_ in ed:
                        if t_ in bwd and s_ not in bwd:
                            bwd.add(s_)
                            ch = True
                assert not (Wa & bwd)
                m = min(emin[c] for c in bwd)
                ma = min([emin[c] for c in emin if c not in Wa])
                unb = any(v >= INF for v in tv)
                stats["unbounded"] += unb
                stats["c3"] += not m <= mu
                drop = m < mu
                cores = [(4 * t[(zn, False)] - d) // 9 for zn in (0, 1, 2) if t[(zn, False)] < INF]
                faithful = (ma == m) and not unb and bool(cores) and min(cores) == m
                stats["drop"] += drop
                stats["faithful"] += faithful
                stats["faithful_drop"] += drop and faithful
                out.append(
                    f"  {name}({u}) {sign}: E-classes {len(emin)} corner x={x} z={z} t={['inf' if v >= INF else v for v in tv]} "
                    f"m={m} mu={mu} m_a={ma} min-down-core={min(cores) if cores else None} entry={min(wit) if wit else None} "
                    f"27min={27 * i} Wa-mins={sorted(emin[c] for c in Wa)} Bwd-mins={sorted(emin[c] for c in bwd)} "
                    f"{'DROP(m<mu) ' if drop else ''}{'faithful' if faithful else 'not-faithful'}"
                    f"{'' if ok1 else ' C1-FAIL'}{'' if ok2 else ' C2-FAIL'}")
    out.insert(0, f"== world {d}: {stats}")
    return out


def selftest() -> None:
    for d in (5, 13, 29):
        W = World(d, 1, 1)
        for n in list(range(1, 3000)) + [2**63 * u - 5 * d for u in range(1, 40)]:
            assert W.cls(n) == worlds.cls(n), (d, n)


def main() -> None:
    selftest()
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    control = "--control" in sys.argv
    umax, limit = int(args[0]), int(args[1])
    for d in map(int, args[2:]):
        for line in analyse(World(d, umax, limit), control):
            print(line, flush=True)


main()
