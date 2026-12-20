"""Independent finite control for part m-a0317ebc2c3b (Dingus155, stdlib, exact integers).

Pair (2n, 2n+1) in world T_d(x) = x/2 (x even), (3x+d)/2 (x odd).  With f = [orbit reaches 1]:
f(2n) = f(n) and f(2n+1) = f(3n + (3+d)/2), so
    Viol_d(X)  = #{1 <= n <= X : f(n) = 1, f(3n + (3+d)/2) = 0}      (orientation true -> false)
    Viol'_d(X) = #{1 <= n <= X : f(n) = 0, f(3n + (3+d)/2) = 1}.
Written from the statement; no code from the harness is imported.  Finite counts prove nothing beyond X.

    python3 -I viol_control.py            # worlds -1, 5 to X = 2^22; world 1 to X = 2^20 (must give 0);
                                          # then 3x+1 with T(5) := 10 planted (table broken at one point)
"""
import sys


def labels(d: int, bound: int) -> bytearray:
    """lab[m] = 1 iff the T_d-orbit of m contains 1, for 1 <= m <= bound."""
    lab = bytearray(bound + 1)
    for m in range(1, bound + 1):
        x = m
        steps = 0
        seen = None
        while True:
            x = (3 * x + d) >> 1 if x & 1 else x >> 1
            if x < m:
                lab[m] = lab[x]
                break
            if x == 1 or m == 1 and x == m:
                lab[m] = 1
                break
            steps += 1
            if steps == 400:
                seen = {x}
            elif steps > 400:
                if x in seen:  # a cycle that never drops below m
                    cyc = {x}
                    y = (3 * x + d) >> 1 if x & 1 else x >> 1
                    while y != x:
                        cyc.add(y)
                        y = (3 * y + d) >> 1 if y & 1 else y >> 1
                    lab[m] = 1 if 1 in cyc else 0
                    break
                seen.add(x)
    return lab


def run(d: int, kmax: int) -> None:
    c = (3 + d) // 2
    X = 1 << kmax
    lab = labels(d, 3 * X + c)
    v = vp = ones = 0
    marks = {1 << k for k in range(8, kmax + 1, 2)}
    print(f"world 3x{d:+d}: pair (n, 3n+{c});  X | p = share reaching 1 | Viol/X | Viol'/X | p(1-p)")
    for n in range(1, X + 1):
        a, b = lab[n], lab[3 * n + c]
        ones += a
        if a and not b:
            v += 1
        elif b and not a:
            vp += 1
        if n in marks:
            p = ones / n
            print(f"  2^{n.bit_length() - 1:<2d} | {p:.4f} | {v / n:.4f} ({v}) | {vp / n:.4f} ({vp}) | {p * (1 - p):.4f}")


def run_plant5(kmax: int) -> None:
    """3x+1 with the planted persistent minimum T(5) := 10 (CONTROLS rows 13, 19): reach-1 = never visits 5.
    Same sign, same d, same dynamics above 5; only the table on [1, 5] differs."""
    X = 1 << kmax
    bound = 3 * X + 2
    lab = bytearray(bound + 1)
    for m in range(1, bound + 1):
        x = m
        while True:
            if x == 5:
                lab[m] = 0
                break
            if x == 1:
                lab[m] = 1
                break
            if x < m:
                lab[m] = lab[x]
                break
            x = (3 * x + 1) >> 1 if x & 1 else x >> 1
    v = vp = ones = 0
    marks = {1 << k for k in range(8, kmax + 1, 2)}
    print("world 3x+1 with T(5) := 10 planted: pair (n, 3n+2);  X | p | Viol/X | Viol'/X | p(1-p)")
    for n in range(1, X + 1):
        a, b = lab[n], lab[3 * n + 2]
        ones += a
        if a and not b:
            v += 1
        elif b and not a:
            vp += 1
        if n in marks:
            p = ones / n
            print(f"  2^{n.bit_length() - 1:<2d} | {p:.4f} | {v / n:.4f} ({v}) | {vp / n:.4f} ({vp}) | {p * (1 - p):.4f}")


if __name__ == "__main__":
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 22
    run(-1, top)
    run(5, top)
    run(1, min(top, 20))
    run_plant5(top)
