"""World 3x+d control (usage: worlds.py UMAX D) for the S46 two-order link structure (stdlib, exact integers).

Transported doors (offsets scaled by 5, as in CONTROLS row 1):
  A(u)=2^40 u-5, B(u)=2^63 u-25, C(u)=2^67 u-85
  left(u): A(u)~B(u)   turn(u): A(u)~B(2u)   right(u): B(u)~C(u)
Traded order T: the world-1 formulas on door indices
  T(left u)=8 left(u), T(turn u)=8 turn(u), T(right u)=36864 factor(u) right(u).
Secondary order: PROXY ONLY (the real PowerDoorOrder.rank is not instantiated):
  grade on doors, 8 left, 8 turn, 9 right.
Output: T-active doors (Kruskal), their links under the proxy, F/E partitions,
protected-pair preservation, and the cut-level case (I)/(II)/(III) of each left door.
"""
import sys

D = int(sys.argv[2]) if len(sys.argv) > 2 else 5
CYC = {}


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + D) // 2


def cls(n: int) -> int:
    """least member of the ordinary class of n in 3x+5 (cycle minimum)."""
    path = []
    while n not in CYC:
        if n < 65536:
            # find cycle from here
            seen = {}
            x = n
            while x not in seen:
                seen[x] = len(seen)
                x = step(x)
            y = x
            cyc = [y]
            z = step(y)
            while z != y:
                cyc.append(z)
                z = step(z)
            m = min(cyc)
            for w in seen:
                CYC[w] = m
            break
        path.append(n)
        n = step(n)
    return CYC[n]


def left(u: int) -> int:
    return 7570 + 294912 * (2**65 * u - 7)


def right(u: int) -> int:
    return 7570 + 294912 * (2**65 * u - 3)


def turn(u: int) -> int:
    return 7570 + 294912 * (2**63 * (9 * u) - 7)


def factor(u: int) -> int:
    if u % 3 == 0:
        return 257
    for k, f in ((2048, 257), (1024, 513), (512, 1025), (256, 2049), (128, 4097), (64, 8193), (32, 16385), (16, 32769)):
        if u % k == 0:
            return f
    return 65537


def A(u: int) -> int:
    return 2**40 * u - D


def B(u: int) -> int:
    return 2**63 * u - 5 * D


def C(u: int) -> int:
    return 2**67 * u - 17 * D


class UF:
    def __init__(self) -> None:
        self.p: dict[int, int] = {}

    def find(self, x: int) -> int:
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, x: int, y: int) -> bool:
        a, b = self.find(x), self.find(y)
        if a == b:
            return False
        self.p[max(a, b)] = min(a, b)
        return True

    def parts(self, verts: list[int]) -> list[list[int]]:
        g: dict[int, list[int]] = {}
        for v in verts:
            g.setdefault(self.find(v), []).append(v)
        return sorted(g.values())


def main() -> None:
    umax = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    # doors with left-index position below umax
    edges = []  # (Tkey, Vkey, name, u, armclass1(d-arm), armclass2(9d-arm))
    for u in range(1, umax + 1):
        edges.append((8 * left(u), 8 * left(u), "left", u, cls(B(u)), cls(A(u))))
        if 9 * u < 4 * umax:
            edges.append((8 * turn(u), 8 * turn(u), "turn", u, cls(B(2 * u)), cls(A(u))))
        if 4608 * factor(u) * u <= umax * 40000:  # keep some right doors past the left range for V
            edges.append((36864 * factor(u) * right(u), 9 * right(u), "right", u, cls(C(u)), cls(B(u))))
    verts = sorted({e[4] for e in edges} | {e[5] for e in edges})
    print("classes met (cycle minima):", verts)
    tmax = 8 * left(umax)
    Tsorted = sorted(e for e in edges if e[0] <= tmax)
    Vsorted = sorted(edges, key=lambda e: (e[1], e[0]))
    uf = UF()
    tact = []
    for e in Tsorted:
        if uf.union(e[4], e[5]):
            tact.append(e)
    print("T-active doors:", [(e[2], e[3], e[4], e[5]) for e in tact], "parts", uf.parts(verts))
    ufv = UF()
    vact = []
    for e in Vsorted:
        if ufv.union(e[4], e[5]):
            vact.append(e)
    print("V-active doors (proxy):", [(e[2], e[3], e[4], e[5]) for e in vact], "parts", ufv.parts(verts))
    for e in tact:
        T, _, name, u, c1, c2 = e
        f = UF()
        for g in Tsorted:
            if g[0] < T:
                f.union(g[4], g[5])
        fparts = f.parts(verts)
        # link: first V edge that closes d on top of F
        h = UF()
        h.p = dict(f.p)
        link = None
        for g in Vsorted:
            before = dict(h.p)
            h.union(g[4], g[5])
            if h.find(c1) == h.find(c2):
                link = g
                h.p = before
                break
        eparts = h.parts(verts)
        # p0
        p0 = 1
        if name == "left":
            p0 = u + 1
        elif name == "turn":
            p0 = 9 * u // 4 + 1
        else:
            p0 = 4608 * factor(u) * u
        assert 8 * left(p0) > T and (p0 == 1 or 8 * left(p0 - 1) <= T)
        xf = min(v for v in verts if v != D and f.find(v) != f.find(1))
        new = [(r, s) for r in verts for s in verts if r < s and f.find(r) != f.find(s) and h.find(r) == h.find(s)]
        case = ""
        if name == "left":
            cB, cA = c1, c2
            minB = min(v for v in verts if f.find(v) == f.find(cB))
            minA = min(v for v in verts if f.find(v) == f.find(cA))
            cs = []
            if f.find(cB) != f.find(1) and minB < 2**40 * u:
                cs.append("I(y=B-arm, F-source %d)" % minB)
            if f.find(cA) != f.find(1):
                cs.append("II(y=A-arm, min %d)" % minA)
            third = [v for v in verts if v != D and f.find(v) not in (f.find(1), f.find(cA), f.find(cB))]
            if third:
                cs.append("III-possible(third classes %s)" % third)
            case = "; ".join(cs)
        print(f"d={name}({u}) arms(d,9d-)=({c1},{c2}) p0={p0} F={fparts} X_F={xf} "
              f"link={link[2]}({link[3]}) E={eparts} newly-identified={new} {case}")


main()
