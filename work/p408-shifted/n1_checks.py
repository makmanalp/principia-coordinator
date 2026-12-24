"""Independent finite checks for n-be6efed83d (Shifted odd states). Stdlib, exact integers.

Written from the note's statements (no code from the note). Pandoro408, 24 Dec 2026.
Run: python3 -I n1_checks.py
"""

from math import gcd, log


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def check_section5(ns: list[int]) -> None:
    """Section 5 control: t_j = 2*8^(n-j)*9^j - 1, pairs (5t_j, 7t_j)."""
    for n in ns:
        ok = True
        for j in range(n):
            t = 2 * 8 ** (n - j) * 9**j - 1
            tn = 2 * 8 ** (n - j - 1) * 9 ** (j + 1) - 1
            ok &= t % 16 == 15 and (9 * t + 1) % 8 == 0 and (9 * t + 1) // 8 == tn
            u, v = 5 * t, 7 * t
            # odd-to-odd steps 2^e x' = 3x+1
            e1u, e1v = v2(3 * u + 1), v2(3 * v + 1)
            u1, v1 = (3 * u + 1) >> e1u, (3 * v + 1) >> e1v
            e2u, e2v = v2(3 * u1 + 1), v2(3 * v1 + 1)
            u2, v2_ = (3 * u1 + 1) >> e2u, (3 * v1 + 1) >> e2v
            ok &= (e1u, e2u, e1v, e2v) == (1, 2, 2, 1)
            ok &= (u2, v2_) == (5 * tn, 7 * tn)
            ok &= gcd(u1, v1) == 1 and u1 == (15 * t + 1) // 2 and v1 == (21 * t + 1) // 4
            ok &= max(u, v) // gcd(u, v) == 7
        print(f"sec5 n={n}: {'PASS' if ok else 'FAIL'}")


def odd_cycles(c: int, xmax: int, maxlen: int = 4000) -> list[list[int]]:
    """Primitive cycles of the odd map x -> (3x+c)/2^e in the 3x+c world, entered from odd x < xmax."""
    seen: set[int] = set()
    cycles = []
    for x0 in range(1, xmax, 2):
        if x0 in seen or x0 % 3 == 0 and False:
            continue
        path: dict[int, int] = {}
        x = x0
        while x not in path and x not in seen and len(path) < maxlen and x < 10**15:
            path[x] = len(path)
            y = 3 * x + c
            x = y >> v2(y)
        if x in path:
            cyc = list(path)[path[x] :]
            g = 0
            for s in cyc:
                g = gcd(g, s)
            if g == 1:
                cycles.append(cyc)
        seen.update(path)
    return cycles


def aggregate(cyc: list[int], c: int) -> tuple[int, float, float]:
    """Check g_i g_{i+1} | x_i - x_{i+r} for all r != 0; return (#failures, min over r of
    sum log H / sum log M, min over r of the expensive fraction at eps = 1/4)."""
    K = len(cyc)
    fails = 0
    worst = 1.0
    worst_exp = 1.0
    for r in range(1, K):
        sh = sl = 0.0
        nexp = 0
        for i in range(K):
            a, b = cyc[i], cyc[(i + r) % K]
            a1, b1 = cyc[(i + 1) % K], cyc[(i + 1 + r) % K]
            g, g1 = gcd(a, b), gcd(a1, b1)
            if (a - b) % (g * g1):
                fails += 1
            M = max(a, b)
            H = M // g
            sl += log(M)
            sh += log(H)
            nexp += H >= M**0.75
        if sl > 0:
            worst = min(worst, sh / sl)
        worst_exp = min(worst_exp, nexp / K)
    return fails, worst, worst_exp


def world_table() -> None:
    print("\nworld transfer (row 1): primitive cycles of 3x+c, c odd, 3 !| c")
    print(" c   K   P    fails(g_i g_{i+1} | x_i-x_{i+r})  min_r sumlogH/sumlogM  min_r expensive frac (eps=1/4)")
    for c in [1, -1, 5, -5, 7, 11, 13, -13, 17, 23, 29, 31, 37, 41, 47, 53, 59, 61, 233, 269, -139]:
        for cyc in odd_cycles(c, 3000 if abs(c) < 100 else 20000):
            if min(cyc) <= 0 or len(cyc) < 2:
                continue
            f, w, we = aggregate(cyc, c)
            print(f"{c:4d} {len(cyc):3d} {max(cyc):6d}  {f:5d}   {w:.3f}   {we:.3f}")


def broken_scaled() -> None:
    """Broken input: a non-primitive cycle (all states share p | c). The coprimality of g_i, g_{i+1} uses
    that no state shares a factor with the correction; scaling a 3x+5 cycle by 7 gives a 3x+35 cycle."""
    print("\nbroken input: 7 x (primitive 3x+5 cycle) as a cycle of 3x+35")
    for cyc in odd_cycles(5, 200):
        if min(cyc) <= 0 or len(cyc) < 3:
            continue
        sc = [7 * s for s in cyc]
        K = len(sc)
        for r in range(1, K):
            for i in range(K):
                a, b = sc[i], sc[(i + r) % K]
                a1, b1 = sc[(i + 1) % K], sc[(i + 1 + r) % K]
                g, g1 = gcd(a, b), gcd(a1, b1)
                if (a - b) % (g * g1):
                    print(f"  witness: cycle {sc[:6]}..., r={r}, i={i}: g_i={g}, g_i+1={g1}, x_i-x_i+r={a-b}")
                    return
    print("  no witness found")


def shift_zero() -> None:
    """Broken input for the lemma: r = 0 (or a doubled lap, centers repeat): H_i = 1 at every date."""
    cyc = odd_cycles(5, 200)[1]
    print(f"\nbroken input r=0 on {cyc}: heights", {max(a, a) // gcd(a, a) for a in cyc}, "(all bounded: the line u=v)")


def anton_control(Ks: list[int]) -> None:
    """anton's control: x_i = 2^(2K-i) 3^i a - 1, a = prod_{r<=K}(3^r - 2^r), 0<=i<=2K.
    Paired gcds are 1; prod_{i<K} x_{i+r}/x_i telescopes to r boundary factors."""
    print("\nanton product-savings control (exact):")
    for K in Ks:
        a = 1
        for r in range(1, K + 1):
            a *= 3**r - 2**r
        xs = [2 ** (2 * K - i) * 3**i * a - 1 for i in range(2 * K + 1)]
        ok = all((3 * xs[i] + 1) == 2 * xs[i + 1] for i in range(2 * K))
        allone = all(gcd(xs[i], xs[i + r]) == 1 for r in range(1, K + 1) for i in range(K))
        r = K // 2
        sumH = sum(log(max(xs[i], xs[i + r])) for i in range(K))  # all gcds 1, so H = M
        num = sum(log(xs[i]) for i in range(K, K + r)) - sum(log(xs[i]) for i in range(r))
        print(f"  K={K}: path ok={ok}, all gcd 1={allone}; r={r}: sum log H = {sumH:.1f}, "
              f"log prod ratio = {num:.1f} ({r} boundary pairs)")


if __name__ == "__main__":
    check_section5([2, 8, 32, 128, 256, 1024])
    world_table()
    broken_scaled()
    shift_zero()
    anton_control([4, 8, 16])
