"""Generate the TwoLevelKLambda5 certificate: series constants and Stern-Brocot walk (Lean-faithful)."""
import json
import sys
import time

sys.set_int_max_str_digits(0)

D = int(sys.argv[1]) if len(sys.argv) > 1 else 21200
P = 10**D
LO = 10**2000
H = 10**10499
DK = 12000


def nterms(b: int, c: int) -> int:
    n = 0
    v = c
    while v < P:
        v *= b
        n += 1
    return n


def ser(b: int, n: int) -> int:
    t = 0
    pw = 1
    for i in range(n):
        pw *= b
        t += P // ((i + 1) * pw)
    return t


def main() -> None:
    t0 = time.time()
    n2 = nterms(2, 1)  # P <= 2^n2
    n3 = nterms(3, 2)  # P <= 2*3^n3
    A = ser(2, n2)
    B = ser(3, n3)
    print("D", D, "n2", n2, "n3", n3, "series s", round(time.time() - t0, 1), file=sys.stderr)
    L2lo, L2hi = A - 1, A + n2 + 1
    L3lo, L3hi = A + B - 2, A + B + n2 + n3 + 2
    p, q, r, s, cur = 1, 1, 2, 1, 1
    steps = 0
    states = [(0, p, q, r, s, cur)]
    while True:
        if H < cur:
            break
        a = max(cur, LO)
        ok = (q + s <= cur) or (s * P <= DK * a * a * max(r * L2lo - s * L3hi, 0))
        if not ok:
            print("CHECK FAIL at step", steps, file=sys.stderr)
            sys.exit(1)
        m = q + s  # Lean: max cur (q + s) with the old q, s (the mediant's denominator)
        if (p + r) * L2hi < (q + s) * L3lo:
            p, q = p + r, q + s
        elif (q + s) * L3hi < (p + r) * L2lo:
            r, s = p + r, q + s
        else:
            print("UNDECIDED at step", steps, file=sys.stderr)
            sys.exit(1)
        cur = max(cur, m)
        steps += 1
        if steps % 10000 == 0:
            states.append((steps, p, q, r, s, cur))
    states.append((steps, p, q, r, s, cur))
    print("steps", steps, "time", round(time.time() - t0, 1), file=sys.stderr)
    json.dump({"D": D, "n2": n2, "n3": n3, "A": str(A), "B": str(B), "steps": steps,
               "states": [[str(x) for x in st] for st in states]},
              open(f"cert_{D}.json", "w"))


main()
