#!/usr/bin/env python3
"""Shell family at the address B2* = -106/243 of row (2,2) (root -1 germ of the upper arm; not u*).  Exact integers.
X = 1875 + 6561 n = 2^N y (y odd), B = 658 + 2304 n = (256 X - 318)/729.
Checks: (1) T^8(9B-1) = X - 1 and T^(8+N)(9B-1) = 3^N y - 1 (the released value C);
        (2) the lower arm: least clock m with 324 T^m(B) <= B, and the cycle point T^m(B) mod y that the lower arm shadows at entry;
        (3) the clock at which C enters [1, B/324], against N (first 300 members of each shell)."""
import statistics
def T(n): return n//2 if n % 2 == 0 else (3*n + 1)//2
def it(n, k):
    for _ in range(k): n = T(n)
    return n
print('# N\tmembers\tlower_clock(min..max)\tT^m(B) mod y (cycle point shadowed at entry)\tupper clock - (8+N): min\tmedian\tmax\tmedian/(N)\tshare upper clock > 4N')
for N in list(range(17, 41)) + [48, 56, 64]:
    inv = pow(2, -N, 6561); y0 = 1875 * inv % 6561            # 2^N y = 1875 mod 6561
    ys = []; y = y0 if y0 % 2 else y0 + 6561
    while len(ys) < 300: ys.append(y); y += 2*6561
    lc = set(); ab = set(); up = []
    for y in ys:
        X = (1 << N) * y; assert (X - 1875) % 6561 == 0 and (256*X - 318) % 729 == 0
        B = (256*X - 318)//729; n = (X - 1875)//6561; assert B == 658 + 2304*n and B % 2304 == 658
        assert it(9*B - 1, 8) == X - 1 and it(9*B - 1, 8 + N) == 3**N * y - 1
        x = B; m = 0
        while 324*x > B: x = T(x); m += 1
        lc.add(m); ab.add((x % y, (x - x % y)//y == 3**((x - x % y)//y).bit_length() if False else 0))
        c = 3**N * y - 1; k = 0
        while 324*c > B: c = T(c); k += 1
        up.append(k)
    up.sort()
    print('%d\t%d\t%d..%d\t%s\t%d\t%d\t%d\t%.2f\t%.3f' % (N, len(ys), min(lc), max(lc), ("1 only" if {t[0] for t in ab} == {1} else "%d distinct values" % len({t[0] for t in ab})), up[0], up[len(up)//2], up[-1], up[len(up)//2]/N, sum(1 for k in up if k + 8 + N > 4*N)/len(up)))
