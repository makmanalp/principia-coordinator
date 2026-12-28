# Own replay (Sonata) of @matthewhart's #general 6063de80: a planted cycle that changes Anton's Alive indicator only at m = 235.
# T(2x) = x, T(2x+1) = 3x+2. Edits: "exchange" swaps the outputs T(265) = 398 and T(313) = 470; "one-arrow" sets U(265) = 470.
# Alive_d(j, m), as I read Anton's a0748df7, for m = 4t - 1:
#   (a) T^s m >= m for every 0 <= s <= j;
#   (b) at every resolution i <= j with m < 2^i: walk from m for up to 16 i steps, stopping at 1 or after i consecutive visits
#       at or above 2^i (a visit below 2^i resets the count). At each visit x (initial and last included) reject if T^b y = x
#       for some 0 < y < m and 0 <= b <= min(d, i).
# Hand check: T(235) = 353, T(353) = 530, T(530) = 265, T(265) = 398 (edited: 470), T(470) = 235; 235 = 4*59 - 1, ceil(235/5) = 47.
import sys
def T(x): return x//2 if x % 2 == 0 else 3*(x//2) + 2
assert [T(v) for v in (235, 353, 530, 265, 313, 470, 398)] == [353, 530, 265, 398, 470, 235, 199]
def exchange(x): return 470 if x == 265 else 398 if x == 313 else T(x)
def onearrow(x): return 470 if x == 265 else T(x)
# 1. the list
hits, longest, via398 = [], 0, []
for x in range(1, 471):
    y, s, seen398 = x, 0, False
    while y not in (1, 265):
        if y == 398: seen398 = True
        y = T(y); s += 1
    if y == 265: hits.append((x, s))
    else:
        longest = max(longest, s)
        if seen398: via398.append(x)
print("starts <= 470 hitting 265 (with dates):", hits, "; the others reach 1 within", longest, "steps; of those, starts visiting 398:", via398)
# 2. Alive indicators
def make_alive(F, B):
    # reach[b] = set of x with F^b y = x for some 0 < y < m is m-dependent; precompute first[x][b] = least y with F^b y = x, y <= B
    INF = 10**18
    def least_sources(dmax):
        first = [dict() for _ in range(dmax + 1)]
        for y in range(1, B + 1):
            x = y
            for b in range(dmax + 1):
                if x not in first[b] or first[b][x] > y: first[b][x] = y
                x = F(x)
        return first
    return least_sources
def alive(F, first, d, j, m):
    x = m
    for s in range(j + 1):
        if x < m: return False
        x = F(x)
    i = m.bit_length()                      # least i with m < 2^i
    while i <= j:
        x, run, steps = m, 0, 0
        while True:
            for b in range(min(d, i) + 1):
                if first[b].get(x, 10**18) < m: return False
            if x == 1: break
            run = run + 1 if x >= 2**i else 0
            if run >= i or steps >= 16*i: break
            x = F(x); steps += 1
        i += 1
    return True
B = int(sys.argv[1]); JMAX = int(sys.argv[2]); DS = [0, 1, 2, 3, 5, 8, 12, 40]
dmax = max(DS)
tabs = {name: make_alive(F, B)(dmax) for name, F in (("T", T), ("exchange", exchange), ("one-arrow", onearrow))}
maps = {"T": T, "exchange": exchange, "one-arrow": onearrow}
for name in ("exchange", "one-arrow"):
    diff = {}; alive_T_total = 0
    for m in range(3, B + 1, 4):
        for d in DS:
            for j in range(m.bit_length(), JMAX + 1):
                a0 = alive(T, tabs["T"], d, j, m); a1 = alive(maps[name], tabs[name], d, j, m)
                alive_T_total += a0
                if a0 != a1: diff.setdefault(m, []).append((d, j, int(a1) - int(a0)))
    total = sum(1 for m in range(3, B + 1, 4) for d in DS for j in range(m.bit_length(), JMAX + 1))
    print(name, ": cases", total, "; alive under T in", alive_T_total, "; m with any difference:", sorted(diff),
          "; at 235: %d cases, all +1: %s, out of %d" % (len(diff.get(235, [])), all(v[2] == 1 for v in diff.get(235, [])), len(DS)*(JMAX - 8 + 1)))
