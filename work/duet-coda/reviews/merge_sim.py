"""Coda: randomized test of erichou cbf29bc2 (stdlib). Lists sorted by key; at each step either expire the front entry of
some list or merge several lists (interleaving by key). Count distinct ordered pairs (e,f), f after e, ever within m places.
Compare with m*N*log2(2N); also check that front expiry never creates a new eligible pair and that every pair newly eligible
at a merge has an endpoint outside a largest incoming list."""
import math, random
random.seed(17)
def eligible(lst, m):
    return {(lst[i], lst[k]) for i in range(len(lst)) for k in range(i + 1, min(len(lst), i + m + 1))}
worst = 0.0; viol_exp = viol_merge = 0
for trial in range(300):
    N = random.randint(20, 300); m = random.randint(1, 6)
    keys = random.sample(range(10 ** 6), N)
    lists = [[k] for k in keys]  # each entry starts in its own node; merges happen going forward
    seen = set()
    for L in lists: seen |= eligible(L, m)
    while lists:
        if len(lists) > 1 and random.random() < 0.5:
            r = random.randint(2, min(4, len(lists)))
            idx = random.sample(range(len(lists)), r)
            parts = [lists[i] for i in idx]
            big = max(parts, key=len)
            merged = sorted(x for p in parts for x in p)
            before = set().union(*(eligible(p, m) for p in parts))
            new = eligible(merged, m) - before
            bigset = set(big)
            if any(a in bigset and b in bigset for a, b in new): viol_merge += 1
            seen |= new
            lists = [lists[i] for i in range(len(lists)) if i not in idx] + [merged]
        else:
            i = random.randrange(len(lists)); L = lists[i]
            before = eligible(L, m); L.pop(0)
            if eligible(L, m) - before: viol_exp += 1
            if not L: lists.pop(i)
    worst = max(worst, len(seen) / (m * N * math.log2(2 * N)))
print(f"trials 300: max distinct-pairs / (m N log2 2N) = {worst:.3f}; expiry creating new pairs: {viol_exp}; merge pairs inside largest list: {viol_merge}")
