"""Coda: realizable-word version. Lifts Y with F_j = 2^{v2(Y_j)} in {1,2,4}, 2^{b_j} Y_{j+1} = 3 Y_j + F_j.
Claim (22068f78): given Y_0 mod 81, the lift at cut s mod 3^{s+4} * 2^{B_d-B_s} determines the block word F_0..F_{d-1}."""
from itertools import product
def ok_clock(b):
    for i in range(len(b)):
        B = 0
        for j in range(i, len(b)):
            B += b[j]; l = j - i + 1
            if not (3 ** l / 2 <= 2 ** B <= 2 * 3 ** l): return False
    return True
cases = bad = 0; nclk = 0
for d in range(1, 9):
    for b in product((1, 2), repeat=d):
        if not ok_clock(b) or b[-1] != 2: continue
        nclk += 1
        Bd = sum(b)
        tables = [dict() for _ in range(d + 1)]
        for Y0 in range(1, 81 * 2 ** (Bd + 3), 1):
            Y = Y0; word = []; Ys = [Y0]; okp = True
            for j in range(d):
                F = Y & -Y
                if F > 4: okp = False; break
                num = 3 * Y + F
                if num % (1 << b[j]): okp = False; break
                word.append(F); Y = num >> b[j]; Ys.append(Y)
            if not okp or (Y & -Y) > 4: continue
            Bs = 0
            for s in range(d + 1):
                key = (Y0 % 81, Ys[s] % (3 ** (s + 4) * 2 ** (Bd - Bs)))
                t = tables[s]
                if key in t and t[key] != tuple(word): bad += 1
                t[key] = tuple(word); cases += 1
                if s < d: Bs += b[s]
print(f"clock words {nclk} (d <= 8), (start, cut) cases {cases}, injectivity failures {bad}")
