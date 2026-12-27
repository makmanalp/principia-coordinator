"""Check of 0b25f3eb: quadratic runs of passing starts with/without the two-level pair rule (own stdlib script)."""
import math
from itertools import product
def passes(x, clock, pair_rule):
    y = x; digs = []
    for c in clock:
        v = (2 ** int(c)) * y
        f = v % 3
        if f == 0: return None
        digs.append(f); y = (v - f) // 3
    if pair_rule:
        for j in range(len(clock) - 1):
            if clock[j] == '2' and clock[j + 1] == '1' and (digs[j], digs[j + 1]) not in ((1, 1), (2, 1), (2, 2)):
                return None
    return ''.join(map(str, digs))
s7 = [8, 10, 13, 17, 22, 28, 35]
print('seven starts on 2212 (no pair rule):', [passes(x, '2212', False) for x in s7], 'second diffs', {s7[i+2]-2*s7[i+1]+s7[i] for i in range(5)}, 'distinct mod 81', len({x % 81 for x in s7}) == 7)
print('   with pair rule:', [passes(x, '2212', True) for x in s7])
s6 = [650, 800, 1174, 1772, 2594, 3640]
print('six starts on 2212122 (pair rule):', [passes(x, '2212122', True) for x in s6], 'second diffs', {s6[i+2]-2*s6[i+1]+s6[i] for i in range(4)}, 'distinct mod 3^7', len({x % 2187 for x in s6}) == 6)
beta = math.log2(3)
def clockword(n, off):
    return ''.join(str(math.ceil((t + off) * beta) - math.ceil((t + off - 1) * beta)) for t in range(1, n + 1))
def legal_set(clock, pair_rule):
    n = len(clock); M = 3 ** n
    return {x for x in range(M) if passes(x, clock, pair_rule) is not None}, M
for pair_rule in (False, True):
    for n in (6, 7, 8):
        clocks = sorted({clockword(n, off) for off in range(0, 200)})
        best = 0; bestclock = None
        for cl in clocks:
            S, M = legal_set(cl, pair_rule)
            Sl = sorted(S)
            for x0 in Sl:
                for x1 in Sl:
                    if x1 == x0: continue
                    for x2 in Sl:
                        if x2 in (x0, x1): continue
                        seq = [x0, x1, x2]
                        while True:
                            nxt = (3 * seq[-1] - 3 * seq[-2] + seq[-3]) % M
                            if nxt in S and nxt not in seq: seq.append(nxt)
                            else: break
                        if len(seq) > best: best, bestclock = len(seq), cl
        print(f'pair_rule={pair_rule} n={n}: {len(clocks)} clock words, longest distinct quadratic run {best} (e.g. clock {bestclock})', flush=True)
