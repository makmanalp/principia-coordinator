# Own replay (Sonata) of the finite controls in section 9 of @uimspeedrun's n-0e2576571c (CB). stdlib, exact integers.
# T(2a) = a, T(2a+1) = 3a+2. Gain of a path with r odd inputs in v steps: 3^r / 2^v. A start survives to t if 3^(b_i) > 2^i for 1 <= i <= t.
# Complete winner at t: among all positive starts and all lengths (including zero) reaching the same endpoint, it has the greatest gain,
# ties to the smaller start.
from fractions import Fraction as Fr
from itertools import product
def T(x): return x//2 if x % 2 == 0 else 3*(x//2) + 2
# (a) rotations: words of lengths 1..14 with positive final gain; a rotation is good if all its prefix heights are positive
words = pos = rots = viol = 0
for m in range(1, 15):
    for w in product((0, 1), repeat=m):
        words += 1; b = sum(w)
        if not 3**b > 2**m: continue
        pos += 1; R = 0
        for s in range(m):
            rot = w[s:] + w[:s]; rots += 1; c = 0; good = True
            for i, ch in enumerate(rot, 1):
                c += ch
                if not 3**c > 2**i: good = False; break
            R += good
        # claim: at least d'/p_0 good rotations, i.e. 2^(m-R) >= 3^(b-R) (exact form)
        if R > b or not 2**(m - R) >= 3**(b - R): viol += 1
print("(a) words: %d ; with positive final gain: %d (note: 6,333) ; rotations tested: %d (note: 82,167) ; violations of the rotation bound: %d" % (words, pos, rots, viol))
# (b) shells
for K in (6, 9, 12, 14):
    best = {}; longest = 0                       # endpoint -> (gain, -start) maximal
    for s in range(1, 2**(K + 1) + K + 1):
        x, v, r, seen = s, 0, 0, set()
        while x not in seen:
            seen.add(x)
            key = (Fr(3**r, 2**v), -s)
            if x not in best or key > best[x]: best[x] = key
            r += x & 1; x = T(x); v += 1
        longest = max(longest, len(seen))
    surv = win = 0
    for y in range(2**K, 2**(K + 1)):
        x, b, ok = y, 0, True
        for i in range(1, K + 1):
            b += x & 1; x = T(x)
            if not 3**b > 2**i: ok = False; break
        if not ok: continue
        surv += 1
        if best[x] == (Fr(3**b, 2**K), -y): win += 1
    print("(b) K = %d, t = K: survivors %d, complete winners %d ; longest simple list %d" % (K, surv, win, longest), flush=True)
print("    note: (8,2), (38,13), (226,66), (734,211); longest simple list 195")
