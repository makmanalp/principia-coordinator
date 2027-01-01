# Own check (Sonata) for part m-436a395f641f: @anton's n-b333c9769a, the four-set gap language A, B, C, D.
# T = shortcut map.  A gap e at odd x: 2^e y = 3x + 1.  A gap word is applied gap by gap; the last gap may be partial (y may stay even).
# Rows (set: [(gaps, destination, need_odd_output)]), D also stops at x = 5 mod 8.
# Companions: A: a = x - 2 or p = 2x - 3 ; B: b = (x - 11)/4 ; C: c = (x - 15)/4 ; D: e = (x - 1)/2.
import sys
from fractions import Fraction as Fr
sys.setrecursionlimit(100000)
def T(x): return (3*x + 1)//2 if x & 1 else x//2
ROWS = {"A": [((1, 2), "A", 0), ((1, 2, 2), "A", 0), ((1, 3), "D", 0), ((1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2), "B", 0)],
        "B": [((1,), "C", 1), ((1, 1, 2), "C", 0), ((1, 1, 1, 2, 2), "B", 0), ((1, 1, 2, 2), "B", 0), ((1, 4), "A", 0), ((1, 1, 4, 2), "A", 0)],
        "C": [((1, 2), "C", 0), ((1, 2, 2), "B", 0), ((1, 1, 2, 2), "B", 0), ((1, 4, 2), "A", 0), ((1, 1, 4, 2), "A", 0), ((1, 4, 3), "D", 0)],
        "D": [((1,), "D", 0)]}
COMP = {"a": lambda x: Fr(x - 2), "p": lambda x: Fr(2*x - 3), "b": lambda x: Fr(x - 11, 4), "c": lambda x: Fr(x - 15, 4), "e": lambda x: Fr(x - 1, 2)}
TYPES = {"A": ("a", "p"), "B": ("b",), "C": ("c",), "D": ("e",)}
def apply(x, gaps, sign=1):
    """output of the gap word from x (2^e y = 3x + sign), or None when not integral; interior outputs must be odd by the next gap."""
    for e in gaps:
        if x % 2 == 0: return None
        n = 3*x + sign
        if n % (1 << e): return None
        x = n >> e
    return x
def step(x, sign): return (3*x + sign)//2 if x & 1 else x//2
# ---- item 1: every transition, every source companion type: the destination companion is a forward iterate of the source companion
def check_transitions(sign=1, comp=COMP, label="3x+1", lo=24, per_row=3000):
    """For each row and source companion type: over principal x >= lo on which the word is integral AND the output is usable in the
    destination set (its companion is an integer: the first parity of every destination row forces that), the destination companion
    must be a forward iterate, at a positive time, of the source companion. Reports the companion word, or the first failing x."""
    print("transitions (%s): per row, up to %d usable principal x >= %d" % (label, per_row, lo))
    allok = True
    for S, rows in ROWS.items():
        for gaps, Dst, needodd in rows:
            t = sum(gaps); mod = 1 << (t + 3)
            base = [x for x in range(1, mod, 2) if apply(x, gaps, sign) is not None]
            for st in TYPES[S]:
                res = {}; n = 0; fail = None; k = 0
                while n < per_row and k < 400000:
                    for r in base:
                        x = r + k*mod
                        if x < lo: continue
                        y = apply(x, gaps, sign)
                        if needodd and y % 2 == 0: continue
                        cands = [(dt, comp[dt](y)) for dt in TYPES[Dst]]
                        cands = [(dt, int(w)) for dt, w in cands if w.denominator == 1]
                        if Dst != "A" and not cands: continue            # output not a site of the destination set
                        v = comp[st](x)
                        if v.denominator != 1 or v <= 0: fail = fail or ("source companion not a positive integer", x); continue
                        v = int(v); n += 1; found = None
                        z, word = v, ""
                        for s_ in range(1, 61):
                            word += str(z & 1); z = step(z, sign)
                            hit = [dt for dt, w in cands if w == z]
                            if hit: found = (hit[0], s_, word); break
                        if not found: fail = fail or ("no companion advance", x)
                        else: res[found] = res.get(found, 0) + 1
                    k += 1
                tag = "%s --%s--> %s from %s" % (S, "".join(map(str, gaps)), Dst, st)
                allok &= fail is None and len(res) >= 1
                print("  %-34s tested %5d ; %s%s" % (tag, n, "; ".join("to %s in %d steps, parities %s (%d)" % (k_[0], k_[1], k_[2], c) for k_, c in sorted(res.items())), " ; FAIL: %s at x = %d" % fail if fail else ""))
    bad = 0
    for x in range(lo, 200000):
        if sign == 1 and x % 8 == 5: bad += step(step(step(x, 1), 1), 1) != step(step((x - 1)//2, 1), 1)
        if sign == -1 and x % 8 == 3: bad += step(step(step(x, -1), -1), -1) != step(step((x + 1)//2, -1), -1)
    print("  D stop: T^3 x = T^2 (companion) fails in %d cases ; all transitions hold: %s" % (bad, allok))
check_transitions()
# ---- marks: a legal path from (set, m) that ends at a D stop
def marks(limit, sets="ABCD", rows=ROWS, sign=1, stopres=5):
    memo = {}
    def reach(S, x):
        k = (S, x)
        if k in memo: return memo[k]
        memo[k] = None                      # guards loops (cycles in the control)
        best = None
        if S == "D" and x % 8 == stopres: best = x
        else:
            for gaps, Dst, needodd in rows[S]:
                if Dst not in sets: continue
                y = apply(x, gaps, sign)
                if y is None or (needodd and y % 2 == 0): continue
                r = reach(Dst, y)
                if r is not None and (best is None or r > best): best = r
        memo[k] = best
        return best
    return reach
reachAD = marks(0, sets="AD")
cnt = above = 0
for m in range(1, 1 << 18, 2):
    r = reachAD("A", m)
    if r is not None: cnt += 1; above += r > m
print("A -> D sublanguage, odd m < 2^18: marked %d (%.2f%%) ; of which some path has its D stop site above m: %d" % (cnt, 100*cnt/(1 << 17), above))
# ---- item 5: the full language on MixedShortcutCandidates below 2^22
def short_descent(r, K=12):
    x, s = r, 1
    for j in range(K + 1):
        if 0 < x < r and s <= (1 << j): return True
        if x & 1: s *= 3
        x = T(x)
    return False
extra = [(6,5,1,15,7),(4,10,81,1275,1007),(5,11,81,2247,1775),(0,9,729,433,303),(0,9,729,604,423),(6,12,81,303,239),(1,10,729,273,191),(4,13,729,6891,4839),(4,13,729,8907,6255),(4,13,729,10251,7199),(0,11,2187,325,303),(0,11,2187,919,859),(0,11,2187,991,927),(0,11,2187,1000,935),(0,11,2187,1090,1019),(0,11,2187,1171,1095),(0,11,2187,2170,2031),(1,12,2187,111,103),(1,12,2187,1213,1135),(1,12,2187,1623,1519)]
mods = [((1 << a) * f, res) for a, _, f, res, _ in extra]
nodesc = [not short_descent(r) for r in range(4096)]
def cand(n):
    return (n % 16 in (7, 11, 15) and nodesc[n % 4096] and n % 9 in (0, 1, 3, 6, 7) and n % 81 != 10 and n % 729 != 592
            and n % 2187 not in (205, 273) and not any(n % m == res for m, res in mods))
full = marks(0)
odd = {S: 0 for S in "ABCD"}; anyodd = 0
for m in range(25, 1 << 18, 2):
    hit = [S for S in "ABCD" if full(S, m) is not None and (S == "A" or COMP[TYPES[S][0]](m).denominator == 1)]
    for S in hit: odd[S] += 1
    anyodd += bool(hit)
print("full language, odd 23 < m < 2^18 (%d of them): marked in A, B, C, D: %s ; in at least one: %d (%.2f%%)" % (((1 << 18) - 24)//2, odd, anyodd, 100*anyodd/(((1 << 18) - 24)//2)))
tot = 0; mk = {S: 0 for S in "ABCD"}; anym = 0; un = []; by16 = {7: [0, 0], 11: [0, 0], 15: [0, 0]}
for n in range(25, 1 << 22, 2):
    if not cand(n): continue
    tot += 1
    hit = [S for S in "ABCD" if full(S, n) is not None and (S == "A" or COMP[TYPES[S][0]](n).denominator == 1)]
    for S in hit: mk[S] += 1
    by16[n % 16][0] += 1; by16[n % 16][1] += bool(hit)
    if hit: anym += 1
    elif len(un) < 12: un.append(n)
print("candidates 23 < n < 2^22: %d ; marked in A, B, C, D: %s ; in at least one: %d (%.3f%%) ; unmarked: %d (%.3f%%)" % (tot, mk, anym, 100*anym/tot, tot - anym, 100*(tot - anym)/tot))
print("   by n mod 16 (candidates, marked):", by16, "; least unmarked candidates:", un)
# ---- item 3: the 3x-1 control, with the mirrored companions (x -> -x): a = x + 2, p = 2x + 3, b = (x + 11)/4, c = (x + 15)/4, e = (x + 1)/2
COMPN = {"a": lambda x: Fr(x + 2), "p": lambda x: Fr(2*x + 3), "b": lambda x: Fr(x + 11, 4), "c": lambda x: Fr(x + 15, 4), "e": lambda x: Fr(x + 1, 2)}
check_transitions(sign=-1, comp=COMPN, label="3x-1, mirrored companions", lo=1, per_row=400)
check_lit = 0
for x in range(5, 4000):
    y = apply(x, (1, 2), -1)
    if y is None: continue
    z = x - 2
    for _ in range(3): z = step(z, -1)
    check_lit += (z == y - 2)
print("control, literal companion a = x - 2 on the row 12 -> A: advance holds in %d cases (so only the mirrored companions work)" % check_lit)
def loops(m, sign=-1, stopres=3, depth=40):
    """does (A, m) have an infinite path? search for a return to a visited state"""
    out = []
    def go(S, x, seen, path):
        if (S, x) in seen: out.append(path); return
        if len(path) > depth or out: return
        for gaps, Dst, needodd in ROWS[S]:
            y = apply(x, gaps, sign)
            if y is None or (needodd and y % 2 == 0): continue
            go(Dst, y, seen | {(S, x)}, path + ["%s:%s" % (S, "".join(map(str, gaps)))])
    go("A", m, frozenset(), [])
    return out[0] if out else None
ctl = marks(0, sign=-1, stopres=3)
for m in (5, 7, 17, 25, 37, 55, 41, 61, 91):
    fin = {S: ctl(S, m) for S in "ABCD"}
    print("control 3x-1, m = %d: finite marks (D stop site) %s ; infinite A-path: %s ; mirrored companions a, b, c, e: %s" % (
        m, {S: v for S, v in fin.items() if v is not None}, loops(m), [str(COMPN[t](m)) for t in "abce"]))
