#!/usr/bin/env python3
"""Independent finite check of the 'powers' claim in Plasma AI's Collatz paper
(intro section "Which powers of a number pass through five?", resting on their
Theorem D(3), polynomial samples).  Written from the statement only; stdlib only.

World d: T_d(x) = x/2 (x even), (3x+d)/2 (x odd), positive integers.
Marks:
  world 1 : f_y(x) = [T-orbit of x passes through y], y in YS (a 'mark' in their sense)
  world -1: class label = least element of the cycle reached (1, 5 or 17)
  world 5 : class label = least element of the cycle reached (1, 5, 19, 23, 187, 347)
Predictions tested (their Theorem D(3) and its worked examples), all as limits:
  P1  f(n), f(n^2), f(n^3) asymptotically independent, each with the natural law
  P2  f(2x) = f(3x) outside density zero
  P3  f(x), f(5x) asymptotically independent
  P4  Pr[f(x^2)=1 and f(x^2+x)=1] -> (p + p^2)/2   (p = natural mean)
Control: world 5, label [5 | n] is invariant and n^j keeps it: P1 must FAIL there.
Usage: python3 -I powers_check.py [samples_per_scale]
"""
from __future__ import annotations

import random
import sys
from collections import Counter

L = 1 << 21  # memo range


def build_labels(d: int, targets: tuple[int, ...]) -> list[int]:
    """label[x] for 1 <= x < L.  world 1 with targets: bitmask of targets visited.
    otherwise: least element of the cycle reached."""
    lab = [-1] * L
    for x0 in range(1, L):
        if lab[x0] >= 0:
            continue
        path = []
        seen: dict[int, int] = {}
        x = x0
        while True:
            if x < L and lab[x] >= 0:
                val = lab[x]
                break
            if x in seen:  # new cycle found
                cyc = path[seen[x]:]
                val = min(cyc) if not targets else 0
                if targets:
                    # on a cycle: mask = targets on the cycle (none for 1,2 unless target 1/2)
                    val = 0
                    for i, t in enumerate(targets):
                        if t in cyc:
                            val |= 1 << i
                for c in cyc:
                    if c < L:
                        lab[c] = val
                # cut path to the pre-cycle part
                path = path[: seen[x]]
                break
            seen[x] = len(path)
            path.append(x)
            x = (3 * x + d) >> 1 if x & 1 else x >> 1
        for y in reversed(path):
            if targets:
                for i, t in enumerate(targets):
                    if y == t:
                        val |= 1 << i
            if y < L:
                lab[y] = val
    return lab


def label_big(x: int, d: int, lab: list[int]) -> int:
    while x >= L:
        x = (3 * x + d) >> 1 if x & 1 else x >> 1
    return lab[x]


def tv_from_product(joint: Counter, n: int) -> float:
    """total variation distance between the empirical joint law and the product of its marginals"""
    k = len(next(iter(joint)))
    margs = [Counter() for _ in range(k)]
    for key, c in joint.items():
        for i in range(k):
            margs[i][key[i]] += c
    keys = set(joint)
    # all product keys
    import itertools

    tot = 0.0
    for key in itertools.product(*[list(m) for m in margs]):
        p = 1.0
        for i in range(k):
            p *= margs[i][key[i]] / n
        tot += abs(joint.get(key, 0) / n - p)
    _ = keys
    return tot / 2


def run_world(d: int, targets: tuple[int, ...], scales: list[int], samples: int, rng: random.Random) -> None:
    lab = build_labels(d, targets)
    print(f"\n=== world 3x{d:+d}  (memo below 2^21)")
    if targets:
        dens = [sum(1 for x in range(1, L) if lab[x] >> i & 1) / (L - 1) for i in range(len(targets))]
        print("  natural means on [1,2^21):", {t: round(p, 4) for t, p in zip(targets, dens)})
    else:
        cnt = Counter(lab[1:])
        print("  class shares on [1,2^21):", {k: round(v / (L - 1), 4) for k, v in sorted(cnt.items())})
    marks = list(range(len(targets))) if targets else [None]
    for mi in marks:
        def f(x: int) -> int:
            v = label_big(x, d, lab)
            return (v >> mi) & 1 if mi is not None else v
        name = f"f_{targets[mi]}" if mi is not None else "class"
        for b in scales:
            lo, hi = 1 << b, 1 << (b + 1)
            j123: Counter = Counter()
            agree23 = 0
            j15: Counter = Counter()
            both = 0
            ones_sq = 0
            ones = 0
            for _ in range(samples):
                n = rng.randrange(lo, hi)
                a, a2, a3 = f(n), f(n * n), f(n * n * n)
                j123[(a, a2, a3)] += 1
                agree23 += f(2 * n) == f(3 * n)
                j15[(a, f(5 * n))] += 1
                if mi is not None:
                    s1, s2 = a2, f(n * n + n)
                    both += s1 and s2
                    ones_sq += s1
                    ones += a
            line = (f"  {name} n~2^{b}: TV(joint(n,n^2,n^3), product)={tv_from_product(j123, samples):.4f}"
                    f"  Pr[f(2n)!=f(3n)]={1 - agree23 / samples:.4f}"
                    f"  TV((n,5n),product)={tv_from_product(j15, samples):.4f}")
            if mi is not None:
                p = ones / samples
                p2 = ones_sq / samples
                line += (f"  p(n)={p:.4f} p(n^2)={p2:.4f} Pr[both x^2,x^2+x]={both / samples:.4f}"
                         f" vs (p+p^2)/2={(p2 + p2 * p2) / 2:.4f}, indep p^2={p2 * p2:.4f}")
                # pattern frequencies of length 3 over (n, n^2, n^3) vs Bernoulli product
                worst = max(abs(j123.get(k, 0) / samples
                                - (p if k[0] else 1 - p) * (p if k[1] else 1 - p) * (p if k[2] else 1 - p))
                            for k in [(i, j, l) for i in (0, 1) for j in (0, 1) for l in (0, 1)])
                line += f"  max|pattern-Bern|={worst:.4f}  minpattern={min(j123.get((i,j,l),0) for i in (0,1) for j in (0,1) for l in (0,1))}"
            print(line, flush=True)
    if d == 5:
        # the invariant label 5 | n: n^j keeps it, so P1 fails for the full class label
        for b in scales[:2]:
            lo, hi = 1 << b, 1 << (b + 1)
            j: Counter = Counter()
            for _ in range(samples):
                n = rng.randrange(lo, hi)
                j[(label_big(n, d, lab) == 5, label_big(n * n, d, lab) == 5)] += 1
            print(f"  [class=5-cycle] n~2^{b}: joint(n,n^2)={dict(j)}  TV from product={tv_from_product(j, samples):.4f}")
        # restricted to n prime to 5
        for b in scales:
            lo, hi = 1 << b, 1 << (b + 1)
            j = Counter()
            m = 0
            while m < samples:
                n = rng.randrange(lo, hi)
                if n % 5 == 0:
                    continue
                m += 1
                j[(label_big(n, d, lab), label_big(n * n, d, lab))] += 1
            print(f"  [n prime to 5] n~2^{b}: TV(joint(n,n^2), product)={tv_from_product(j, samples):.4f}")


def main() -> None:
    samples = int(sys.argv[1]) if len(sys.argv) > 1 else 40000
    rng = random.Random(20261223)
    scales = [10, 14, 18, 22, 30, 45, 60]
    run_world(1, (5, 13, 11), scales, samples, rng)
    run_world(-1, (), scales, samples, rng)
    run_world(5, (), scales, samples, rng)
    # noise floor: TV of 3 independent Bernoulli samples of this size is about sqrt(8/(2*pi*samples))
    print(f"\nsampling noise scale for TV at {samples} samples: about {(8 / samples) ** 0.5 / 2:.4f} (binary triple),"
          " larger for many-valued class labels")


if __name__ == "__main__":
    main()
