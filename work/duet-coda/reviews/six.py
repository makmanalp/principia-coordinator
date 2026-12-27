"""Coda: replay of alfredrossi n-d89f1f10f5 §3 (stdlib). Mod 729, six clocks."""
def flo(k): return (3 ** k).bit_length() - 1 if k >= 0 else -((3 ** (-k)).bit_length())
words = []
for k in range(7):
    w = tuple(flo(j + 1 - k) - flo(j - k) for j in range(6))
    if w not in words: words.append(w)
M = 729
def passes(y, c):
    ds = []
    for t in range(6):
        r = (pow(2, c[t]) * y) % 3
        if r == 0: return False
        d = r  # digit in {1,2} with 2^c y - d divisible by 3
        ds.append(d)
        y = (pow(2, c[t]) * y - d) // 3
    for t in range(5):  # successive clocks (2,1): digit pair must be 11, 21 or 22 (not 12)
        if c[t] == 2 and c[t + 1] == 1 and (ds[t], ds[t + 1]) == (1, 2): return False
    return True
for c in words:
    A = [y for y in range(M) if passes(y, c)]
    diffs = {}
    R = set()
    for x in A:
        for y in A:
            for z in A: R.add(((y - x) % M, (z - y) % M))
    edges = reach = hits = 0
    for d in range(1, M):
        if d % 3 == 0: continue
        Rd = [(u, v) for (u, v) in R if all(((u + t * d) % M, (v + t * d) % M) in R for t in range(1, 6))]
        edges += len(Rd)
        succ = {}
        for u, v in Rd: succ.setdefault(u, []).append(v)
        for h in succ:
            seen = set(); stack = list(succ[h])
            while stack:
                v = stack.pop()
                if v in seen: continue
                seen.add(v); stack.extend(succ.get(v, []))
            reach += len(seen)
            if (h + d) % M in seen: hits += 1
    print("".join(map(str, c)), len(A), len(R), edges, reach, hits)
