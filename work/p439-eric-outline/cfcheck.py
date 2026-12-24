"""Stated CF facts of section 12.4 / Lemma 7, from my own digits (cf_mine.txt)."""
from fractions import Fraction as Fr
import sys
sys.path.insert(0, "<repo>/work/p439-eric-outline")
a = list(map(int, open("<repo>/work/p439-eric-outline/cf_mine.txt").read().split()))
print("digits:", len(a), "first:", a[:12])
# convergents q_i, i = 0.. ; q_{-1}=0, q_0=1
def stats(Q):
    qm1, q = 0, 1
    best, bi, cnt = 0, None, 0
    i = 0
    while q <= Q:
        cnt += 1
        if i + 1 >= len(a): return None
        nxt = a[i + 1]
        if nxt > best: best, bi = nxt, i
        qm1, q = q, a[i + 1] * q + qm1
        i += 1
    return cnt, best, bi
for e in (48, 8192, 65536, 327680):
    Q = 5 * 2 ** e // 2
    cnt, best, bi = stats(Q)
    print(f"Q=(5/2)2^{e}: convergents with q_i<=Q: {cnt} (i=0..{cnt-1}); max following a_(i+1) = {best} after convergent index i={bi} ({'even, below' if bi % 2 == 0 else 'odd, above'}); digit index {bi+1}")
print("max a < 2^32 in prefix:", max(a) < 2 ** 32, " max:", max(a), "at", a.index(max(a)))
# compare with the project file
b = list(map(int, open("<repo>/work/d201-two-level/cf_log2_3_195517.txt").read().split()))
n = min(len(a), len(b))
mism = next((i for i in range(n) if a[i] != b[i]), None)
print("project file digits:", len(b), " agree on common prefix", n, ":", mism is None, "first mismatch:", mism)
print("a[169725] =", a[169725], " a[169724] =", a[169724], " a[169726] =", a[169726])
