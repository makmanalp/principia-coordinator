# Own check (Sonata) of the reversal lemma of supplement H p. 6 by search, and of the vacuity of the 3x+1 test.
# Arms are forms 3^p v + c in the unread quotient v. Exposing the low bit d of v (v = 2 v' + d) and taking one shortcut
# T(2x) = x, T(2x+1) = 3x+2 sends (p, c) to (p, (3^p d + c)/2) if 3^p d + c is even, else to (p + 1, (3 (3^p d + c) + 1)/2).
# Lemma: for two distinct forms there is a common bit word after which a chosen arm is exactly one grade above the other and its
# last step was odd (so its offset is 2 mod 3).
import random, itertools
from collections import deque
def T(x): return x // 2 if x % 2 == 0 else (3*x + 1)//2
def step(arm, d):
    p, c = arm; s = 3**p * d + c
    return ((p, s//2), 0) if s % 2 == 0 else ((p + 1, (3*s + 1)//2), 1)
def find(A, B, depth=26):
    seen = {(A, B)}; q = deque([(A, B, "")])
    while q:
        a, b, w = q.popleft()
        if len(w) >= depth: continue
        for d in (0, 1):
            (a2, oa), (b2, ob) = step(a, d), step(b, d)
            if a2 == b2: continue                                  # merged: not wanted here
            if a2[0] == b2[0] + 1 and oa == 1: return w + str(d), a2, b2
            if (a2, b2) not in seen: seen.add((a2, b2)); q.append((a2, b2, w + str(d)))
    return None
rng = random.Random(1); pairs = [((2, 2), (4, 17)), ((0, 0), (1, 1)), ((0, 1), (0, 2)), ((1, 2), (1, 5)), ((3, 4), (0, 7)), ((2, 5), (2, 8)), ((0, -3), (2, 2)), ((5, 1), (1, 1))]
ok = True
for A, B in pairs:
    for X, Y, name in ((A, B, "first arm higher"), (B, A, "second arm higher")):
        r = find(X, Y)
        if r is None: print("no word found within depth 26 for", A, B, name); ok = False; continue
        w, hi, lo = r
        # verify on actual integers: n = bits of w (low first) + 2^len(w) v
        low = sum(int(ch) << i for i, ch in enumerate(w)); good = True
        for _ in range(50):
            v = rng.randrange(10**6, 10**12); n = low + (v << len(w))
            x = 3**X[0]*n + X[1]; y = 3**Y[0]*n + Y[1]
            for _ in w: x, y = T(x), T(y)
            good = good and x == 3**hi[0]*v + hi[1] and y == 3**lo[0]*v + lo[1] and hi[1] % 3 == 2
        ok = ok and good
        print("forms 3^%d n%+d, 3^%d n%+d, %s: word %s (low bit first) gives 3^%d v%+d over 3^%d v%+d ; checked on 50 integers: %s" % (A[0], A[1], B[0], B[1], name, w, hi[0], hi[1], lo[0], lo[1], good))
print("reversal lemma found and verified for all %d pairs in both orientations: %s" % (len(pairs), ok))
# 3x+1, b = "reaches 1": the three pairs asked for, n <= 10^5 (a direct check; larger ranges are covered by the published verification)
bad = 0
for n in range(1, 100001):
    for p, h in ((2, 2), (4, 17), (0, 1), (1, 1), (1, 2), (3, 4)):
        x = 3**p*n + h; k = 0
        while x != 1 and k < 5000: x = T(x); k += 1
        bad += x != 1
print("3x+1: values of the six forms at n <= 100000 that fail to reach 1: %d (so every D is 0 there: the test is vacuous)" % bad)
