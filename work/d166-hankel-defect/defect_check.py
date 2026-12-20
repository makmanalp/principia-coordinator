"""Independent finite check of svenullrich's n-91f8969536 / n-67d50cd967 (built on anton's constant_on_units).

Statement under test (world d = +1): X >= 512, N = X // 32, L >= 3X, K a field, f : [1, L] -> K with
f(n) = f(T n) whenever n and T n are both in [1, L]  (T n = n/2 or (3n + d)/2).
Columns C_j = (f(X + i + j))_{0 <= i < X}, 0 <= j < N.  Claim:
    columns dependent  <=>  f constant on [1, 2X]  <=>  C_0 = C_1.
Twisted version: f(2t) = a f(t), f(2t+1) = b f(3t+2) on internal edges, (a, b) != (1, 1) units of K:
columns dependent => f = 0 on [1, 2X].

Written from the statements; no code of anton's or sven's was run or translated.

Test R (relation test, covers ALL labels for one coefficient vector c): the labels are the sections of a rank-one
local system on the box graph, i.e. f(n) = w(n) x_comp(n) with one free scalar per component that carries a
section.  For fixed c the set {x : sum_j c_j f(n+j) = 0 for all n in [X, 2X)} is a linear subspace; we compute a
basis over F_p and check that every basis vector is constant (untwisted) or zero (twisted) on [1, 2X].
Test S (label sampling): single-component indicators and random labels; rank of the X x N matrix over F_p.
"""

from __future__ import annotations

import random
import sys

BIG = 2147483647  # proxy for Q in test S: full rank mod BIG implies full rank over Q


def step(n: int, d: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


class Box:
    """Box graph on [1, L] for world d with twist (a, b) over F_p; f(n) = w[n] * x[comp[n]], comp -1 = forced 0."""

    def __init__(self, d: int, L: int, p: int, a: int = 1, b: int = 1) -> None:
        self.d, self.L, self.p = d, L, p
        nxt = [0] * (L + 1)
        for n in range(1, L + 1):
            t = step(n, d)
            nxt[n] = t if 1 <= t <= L else 0  # 0 = no internal edge (exit)
        # weight of the edge n -> T n:  f(n) = e(n) f(T n);  e = a on even n, b on odd n
        comp = [-2] * (L + 1)
        w = [0] * (L + 1)
        ncomp = 0
        roots: list[int] = []
        for s in range(1, L + 1):
            if comp[s] != -2:
                continue
            path = []
            pos = {}
            n = s
            while n != 0 and comp[n] == -2 and n not in pos:
                pos[n] = len(path)
                path.append(n)
                n = nxt[n]
            if n == 0:  # reached an exit vertex: path[-1] is the root of a new tree component
                roots.append(path[-1])
                comp[path[-1]], w[path[-1]] = ncomp, 1
                ncomp += 1
                tail = path[:-1]
            elif n in pos:  # new cycle
                cyc = path[pos[n]:]
                mono = 1
                for v in cyc:
                    mono = mono * (a if v % 2 == 0 else b) % p
                if mono == 1:
                    cid = ncomp
                    ncomp += 1
                    roots.append(n)
                else:
                    cid = -1
                comp[cyc[0]], w[cyc[0]] = cid, (1 if cid >= 0 else 0)
                for v in reversed(cyc[1:]):
                    t = nxt[v]
                    comp[v] = cid
                    w[v] = (a if v % 2 == 0 else b) * w[t] % p if cid >= 0 else 0
                tail = path[:pos[n]]
            else:  # ran into a labelled vertex
                tail = path
            for v in reversed(tail):
                t = nxt[v]
                comp[v] = comp[t]
                w[v] = (a if v % 2 == 0 else b) * w[t] % p if comp[t] >= 0 else 0
        self.comp, self.w, self.ncomp, self.roots = comp, w, ncomp, roots


def nullspace(rows: list[dict[int, int]], nvar: int, p: int) -> list[dict[int, int]]:
    """Basis of {x : row . x = 0 for all rows} over F_p (sparse incremental elimination)."""
    piv: dict[int, dict[int, int]] = {}
    for r in rows:
        r = {k: v % p for k, v in r.items() if v % p}
        while r:
            k = min(r)
            if k not in piv:
                inv = pow(r[k], p - 2, p)
                piv[k] = {j: v * inv % p for j, v in r.items()}
                break
            q = piv[k]
            c = r[k]
            for j, v in q.items():
                nv = (r.get(j, 0) - c * v) % p
                if nv:
                    r[j] = nv
                else:
                    r.pop(j, None)
    free = [j for j in range(nvar) if j not in piv]
    order = sorted(piv, reverse=True)
    basis = []
    for fv in free:
        x = {fv: 1}
        for k in order:
            s = 0
            for j, v in piv[k].items():
                if j != k and j in x:
                    s += v * x[j]
            s = (-s) % p
            if s:
                x[k] = s
        basis.append(x)
    return basis


def relation_test(
    bx: Box, X: int, c: list[int], twisted: bool, affine: bool = False
) -> tuple[int, int, tuple | None]:
    """Return (dim of solution space, number of basis vectors violating the claim, witness).

    affine=True tests phi = -n * t + f with one extra unknown t (index ncomp): the background h(n) = -n.
    """
    p = bx.p
    rows = []
    for n in range(X, 2 * X):
        r: dict[int, int] = {}
        if affine:
            bg = sum(cj * -(n + j) for j, cj in enumerate(c)) % p
            if bg:
                r[bx.ncomp] = bg
        for j, cj in enumerate(c):
            if cj % p == 0:
                continue
            k = bx.comp[n + j]
            if k >= 0:
                r[k] = (r.get(k, 0) + cj * bx.w[n + j]) % p
        rows.append(r)
    basis = nullspace(rows, bx.ncomp + (1 if affine else 0), p)
    bad = 0
    wit = None
    for x in basis:
        vals = set()
        top = 2 * X + 1 if (affine and x.get(bx.ncomp, 0)) else 2 * X
        for n in range(1, top + 1):
            k = bx.comp[n]
            vals.add(bx.w[n] * x.get(k, 0) % p if k >= 0 else 0)
        ok = vals == {0} if twisted else len(vals) == 1
        if not ok:
            bad += 1
            if wit is None:
                wit = (sorted(vals)[:6], {bx.roots[k]: v for k, v in list(x.items())[:4]})
    return len(basis), bad, wit


def rank_mod(M: list[list[int]], p: int) -> int:
    M = [[v % p for v in r] for r in M]
    rk = 0
    ncol = len(M[0])
    for col in range(ncol):
        pr = next((i for i in range(rk, len(M)) if M[i][col]), None)
        if pr is None:
            continue
        M[rk], M[pr] = M[pr], M[rk]
        inv = pow(M[rk][col], p - 2, p)
        prow = [v * inv % p for v in M[rk]]
        M[rk] = prow
        for i in range(rk + 1, len(M)):
            f = M[i][col]
            if f:
                M[i] = [(u - f * v) % p for u, v in zip(M[i], prow)]
        rk += 1
    return rk


def hankel(f: list[int], X: int, N: int) -> list[list[int]]:
    return [[f[X + i + j] for j in range(N)] for i in range(X)]


def vectors(N: int, p: int, rng: random.Random, nrand: int) -> list[tuple[str, list[int]]]:
    out = []
    for q in range(1, N):  # two-term relations 1, lam at distance q
        for lam in range(1, p) if p <= 7 else (1, p - 1, 2, (p + 1) // 2, 3):
            c = [0] * N
            c[0], c[q] = 1, lam
            out.append((f"two-term q={q} lam={lam}", c))
    for q in range(1, N):  # two-term ending at the last column
        c = [0] * N
        c[N - 1 - q], c[N - 1] = 1, p - 1
        out.append((f"two-term-right q={q}", c))
    for _ in range(nrand):  # three- and four-term
        k = rng.choice([3, 4])
        idx = sorted(rng.sample(range(N), k))
        c = [0] * N
        for i in idx:
            c[i] = rng.randrange(1, p)
        out.append((f"sparse{k} {idx}", c))
    for e in (1, 2, 3):  # (S - 1)^e
        coef = [1]
        for _ in range(e):
            coef = [(u - v) % p for u, v in zip([0] + coef, coef + [0])]
        c = [0] * N
        for i, v in enumerate(coef):
            c[i] = v
        out.append((f"(S-1)^{e}", c))
    for _ in range(max(2, nrand // 20)):
        out.append(("dense", [rng.randrange(p) for _ in range(N)]))
    return out


def run_relation(d: int, X: int, L: int, p: int, a: int, b: int, nrand: int, seed: int, affine: bool = False) -> None:
    N = X // 32
    bx = Box(d, L, p, a, b)
    twisted = (a, b) != (1, 1)
    rng = random.Random(seed)
    nbad = 0
    ntest = 0
    first = None
    for name, c in vectors(N, p, rng, nrand):
        dim, bad, wit = relation_test(bx, X, c, twisted, affine)
        ntest += 1
        if bad:
            nbad += 1
            if first is None:
                first = (name, dim, bad, wit)
    tag = f"d={d:+d} X={X} L={L} p={p} twist=({a},{b})" + (" affine" if affine else "")
    print(f"R {tag}: comps={bx.ncomp} vectors={ntest} violating={nbad}" + (f" first={first}" if first else ""))
    sys.stdout.flush()


def run_sampling(d: int, X: int, L: int, seed: int) -> None:
    N = X // 32
    rng = random.Random(seed)
    bx = Box(d, L, BIG)
    low = sorted({bx.comp[n] for n in range(1, 2 * X + 1)})
    lowset = set(low)
    res = {"atom_tests": 0, "atom_full": 0, "random_tests": 0, "random_full": 0}
    notfull = []
    for k in low:  # indicator of each component meeting [1, 2X]
        f = [1 if (n and bx.comp[n] == k) else 0 for n in range(L + 1)]
        if len({f[n] for n in range(1, 2 * X + 1)}) == 1:
            continue
        H = hankel(f, X, N)
        for p in (2, 3, 5, 7, BIG):
            res["atom_tests"] += 1
            r = rank_mod(H, p)
            if r == N:
                res["atom_full"] += 1
            else:
                notfull.append((bx.roots[k], p, r))
    for _ in range(20):
        x = [rng.randrange(0, 3) for _ in range(bx.ncomp)]
        f = [x[bx.comp[n]] if n else 0 for n in range(L + 1)]
        if len({f[n] for n in range(1, 2 * X + 1)}) == 1:
            continue
        H = hankel(f, X, N)
        for p in (2, 3, 5, 7, BIG):
            res["random_tests"] += 1
            if rank_mod(H, p) == N:
                res["random_full"] += 1
    formula_ok = 0  # dependent case: constant on [1, 2X], arbitrary above; rank must be b + [c != 0]
    for _ in range(20):
        cst = rng.randrange(0, 2)
        x = [cst if k in lowset else rng.randrange(0, 2) for k in range(bx.ncomp)]
        f = [x[bx.comp[n]] if n else 0 for n in range(L + 1)]
        m = next((n for n in range(2 * X + 1, 2 * X + N - 1) if f[n] != cst), None)
        bb = 0 if m is None else 2 * X + N - 1 - m
        want = bb + (1 if cst else 0)
        H = hankel(f, X, N)
        formula_ok += all(rank_mod(H, p) == want for p in (2, 3, 5, 7, BIG))
    print(f"S d={d:+d} X={X} L={L}: comps meeting [1,2X]={len(low)} {res} notfull={notfull[:5]} "
          f"dependent-rank-formula ok {formula_ok}/20")
    sys.stdout.flush()


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode in ("R", "A"):
        d, X, L, p, a, b, nrand = (int(v) for v in sys.argv[2:9])
        run_relation(d, X, L, p, a, b, nrand, seed=166, affine=mode == "A")
    else:
        d, X, L = (int(v) for v in sys.argv[2:5])
        run_sampling(d, X, L, seed=166)
