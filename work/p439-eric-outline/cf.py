"""Independent CF of log_2 3 from integer enclosures of 2^N log 2, 2^N log 3 (stdlib only).

log 2 = 2 atanh(1/3), log 3 = log 2 + 2 atanh(1/5).  Fixed-point floors give lower bounds;
upper bounds add an explicit per-term error.  Digits accepted only while the CF of
lo3/hi2 and hi3/lo2 agree (cylinder-convexity argument).
"""
import sys, time

def atanh_inv(k: int, N: int) -> tuple[int, int]:
    """Integers lo <= 2^N atanh(1/k) <= hi."""
    t = (1 << N) // k
    k2 = k * k
    s = 0
    j = 0
    while t:
        s += t // (2 * j + 1)
        t //= k2
        j += 1
    # each term underestimated by < 9/8 + 1; omitted tail < 2
    return s, s + 3 * j + 4

def main() -> None:
    N = int(sys.argv[1])
    t0 = time.time()
    a3lo, a3hi = atanh_inv(3, N)
    a5lo, a5hi = atanh_inv(5, N)
    lo2, hi2 = 2 * a3lo, 2 * a3hi
    lo3, hi3 = lo2 + 2 * a5lo, hi2 + 2 * a5hi
    print("series done", round(time.time() - t0, 1), "s", file=sys.stderr)
    # endpoints x = lo3/hi2 < alpha < y = hi3/lo2
    xn, xd = lo3, hi2
    yn, yd = hi3, lo2
    digits = []
    while xd and yd:
        qx, rx = divmod(xn, xd)
        qy, ry = divmod(yn, yd)
        if qx != qy or rx == 0 or ry == 0:
            break
        digits.append(qx)
        xn, xd = xd, rx
        yn, yd = yd, ry
    print("digits", len(digits), round(time.time() - t0, 1), "s", file=sys.stderr)
    with open(sys.argv[2], "w") as fh:
        fh.write(" ".join(map(str, digits)) + "\n")

main()
