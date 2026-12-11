# (A) every integer gap d != 0 reaches the merged state with positive probability.
from chain import step
def red(d):  # one explicit reduction of |gap| for d>=2 (state (0,-d): y = x-d), returns bits used
    if d % 2 == 0: return [0], d // 2
    if d % 4 == 1: return [0, 1], (3 * d + 1) // 4      # x even, y odd; then x odd, y even
    return [1, 0], (3 * d - 1) // 4                     # x odd, y even; then x even, y odd
mx = 0
for d0 in list(range(1, 200001)):
    for sgn in (1, -1):
        k, m = 0, -sgn * d0; d = d0; n = 0
        while d > 1:
            bits, d2 = red(d)
            for e in bits:
                # for negative gap the roles of x and y swap: flip the desync bits
                ee = e if sgn == 1 or (m % 2 == 0 and k == 0) else 1 - e
                k, m = step(k, m, ee); n += 1
            assert k == 0 and m == -sgn * d2, (d0, sgn, d, k, m)
            d = d2
        # gap 1: y=x-1 merges on x=5 mod 8 (bits 1,0,0); gap -1: y=x+1 on x=4 mod 8 (bits 0,0,1)
        for e in ([1, 0, 0] if sgn == 1 else [0, 0, 1]):
            k, m = step(k, m, e); n += 1
        assert (k, m) == (0, 0), (d0, sgn, k, m)
        mx = max(mx, n)
print("descent ok for 1<=|d|<=200000; longest explicit merging word", mx, "bits")
