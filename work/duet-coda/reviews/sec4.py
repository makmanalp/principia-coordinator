"""Coda: replay of n-d0d2c9847e §4 state machine (stdlib)."""
from collections import deque
def flo(k): return (3 ** k).bit_length() - 1 if k >= 0 else -((3 ** (-k)).bit_length())
words = set()
for k in range(10):
    words.add("".join(str(flo(j + 1 - k) - flo(j - k)) for j in range(9)))
print(sorted(words))
def is_factor(s): return any(s in w for w in words)
def L(f):  # third differences of the 7 digits, stencil (-1,3,-3,1)
    return tuple(-f[i] + 3 * f[i + 1] - 3 * f[i + 2] + f[i + 3] for i in range(4))
def canon(part): return tuple(sorted(tuple(sorted(c)) for c in part))
start = ("", (0, 0, 0, 0), 127, canon([range(7)]))
dist = {start: 0}; q = deque([start]); edges = set(); labeled = 0
while q:
    st = q.popleft(); suf, U, mask, part = st
    for c in (1, 2):
        s2 = suf + str(c)
        if not is_factor(s2): continue
        nsuf = s2[-4:]
        for row in range(128):
            if c == 1 and (row & ~mask) & 127: continue
            f = [2 if (row >> i) & 1 else 1 for i in range(7)]
            Lf = L(f)
            num = [(2 ** c) * U[i] - Lf[i] for i in range(4)]
            if any(x % 3 for x in num): continue
            nU = tuple(x // 3 for x in num)
            nmask = row if c == 2 else 127
            npart = []
            for cl in part:
                a = [i for i in cl if (row >> i) & 1]; b = [i for i in cl if not (row >> i) & 1]
                for g in (a, b):
                    if g: npart.append(g)
            ns = (nsuf, nU, nmask, canon(npart))
            labeled += 1; edges.add((st, ns))
            if ns not in dist: dist[ns] = dist[st] + 1; q.append(ns)
from collections import Counter
cnt = Counter(dist.values())
print("states", len(dist), "distinct edges", len(edges), "labeled transitions", labeled)
print("by distance", [cnt[d] for d in range(max(cnt) + 1)])
print("any state with 7 singletons:", any(len(s[3]) == 7 for s in dist))
