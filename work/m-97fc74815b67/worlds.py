#!/usr/bin/env python3
"""Worlds 3x+5 and 3x-1: the forest ("Active") construction of Row314CriticalTransfer on real orbit
components, with stand-in prices. Exact integers, stdlib only.

World w in {+5, -1}: T(n) = n/2 (n even), (3n+w)/2 (n odd), on positive integers.
Transfer of world-1 residue classes: r mod M -> w*r mod M. Valid callers: b = w (mod 9), arms b and 9b-w.
A shortcut-invariant P is a union of orbit components (cycles), so
  Active U b  <=>  the arms of b are not joined by callers of U-price < U(b)   (Kruskal forest for U),
  Link U b V c <=> c is the caller whose addition (in V order) first joins the arms of b over the
                   graph of callers of U-price < U(b)   (bottleneck edge = Nat.find of Reached).
Stand-in prices (NOT the Lean prices, whose stock function is not transferred):
  old*(b)   = b    on the transferred rows 494 / 4778 (the 'Marked, unit price' branch),
              L*b  on every other valid caller (the 'unmarked' branch),
  price*(b) = L*b  everywhere (rows restored to the ordinary price),
with L = 2^400 (any L larger than max row terminal / 5 gives the same order)."""
import sys, json
L = 2**400
ROWS = {494: (329662941364306, 1711891286065152), 4778: (577913705201746, 1444408272617472)}

class World:
    def __init__(self, w):
        self.w = w; self.cyc = {}; self.memo = {}
    def step(self, n):
        return n // 2 if n % 2 == 0 else (3 * n + self.w) // 2
    def comp(self, n):
        """minimum of the cycle the orbit of n falls into"""
        path = []; x = n
        while True:
            if x in self.cyc: r = self.cyc[x]; break
            if x in self.memo: r = self.memo[x]; break
            path.append(x); x = self.step(x)
            if len(path) > 20000:      # new cycle? find it exactly
                seen = {}; y = x
                while y not in seen: seen[y] = 1; y = self.step(y)
                c = [y]; z = self.step(y)
                while z != y: c.append(z); z = self.step(z)
                m = min(c)
                for e in c: self.cyc[e] = m
                r = m; break
        for p in path:
            if p < 1 << 22: self.memo[p] = r
        return r
    def arms(self, b):
        return self.comp(b), self.comp(9 * b - self.w)

class UF:
    def __init__(self): self.p = {}
    def find(self, x):
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]; x = self.p[x]
        return x
    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b: return False
        self.p[a] = b; return True

def v2(x):
    x = abs(x); k = 0
    while x % 2 == 0: x //= 2; k += 1
    return k

def forest(callers, price, arms):
    """Active set for the price: Kruskal. callers: list of ints; price: dict."""
    uf = UF(); act = []
    for b in sorted(callers, key=lambda c: price[c]):
        if uf.union(*arms[b]): act.append(b)
    return act

def link(b, callers, U, V, arms):
    """the c with Link U b V c, for b Active under U"""
    uf = UF()
    for c in callers:
        if U[c] < U[b]: uf.union(*arms[c])
    x, y = arms[b]
    assert uf.find(x) != uf.find(y), "b not active under U"
    for c in sorted(callers, key=lambda c: V[c]):
        uf.union(*arms[c])
        if uf.find(x) == uf.find(y): return c
    return None

def run(w, NROW, MSMALL, CHAIN, family='all'):
    W = World(w); res = {'world': '3x%+d' % w}
    # transferred rows (parameter n >= 0, values positive)
    rows = {}
    for r, (b0, b1) in ROWS.items():
        s = (w * b0) % b1 if w < 0 else w * b0
        rows[r] = [s + b1 * n for n in range(NROW + 1)]
        assert all(x % 9 == w % 9 and x % 2359296 == (w * 82) % 2359296 for x in rows[r])
    rowset = {b: r for r in rows for b in rows[r]}
    small = [b for b in range(1, MSMALL + 1) if b % 9 == w % 9 and (family == 'all' or b % 288 == (w * 82) % 288)]
    res['family'] = family
    callers = small + sorted(rowset)
    arms = {b: W.arms(b) for b in callers}
    res['cycles'] = sorted(set(W.cyc.values()))
    res['components_met'] = sorted({x for b in callers for x in arms[b]})
    c = len(res['components_met'])
    # Q failure rates
    res['Q_fail_small'] = [sum(arms[b][0] != arms[b][1] for b in small), len(small)]
    par = [b for b in small if b % 288 == (w * 82) % 288]
    res['Q_fail_parent_class_small'] = [sum(arms[b][0] != arms[b][1] for b in par), len(par)]
    for r in rows:
        res['Q_fail_row_%d' % r] = [sum(arms[b][0] != arms[b][1] for b in rows[r][:201]), 201,
                                    sum(arms[b][0] != arms[b][1] for b in rows[r]), len(rows[r])]
    # prices
    old = {b: (b if b in rowset else L * b) for b in callers}
    new = {b: L * b for b in callers}
    nat = {b: b for b in callers}
    rev = {b: (int(bin(b)[:1:-1], 2) << 80) + b for b in callers}       # bit-reversal order (injective)
    hsh = {b: (b * 0x9E3779B97F4A7C15 % (1 << 64)) << 90 | b for b in callers}
    F = {k: forest(callers, p, arms) for k, p in (('old*', old), ('price*', new), ('natural', nat),
                                                    ('bitrev', rev), ('hash', hsh))}
    res['active_count'] = {k: len(v) for k, v in F.items()}
    g = UF()
    for b in callers: g.union(*arms[b])
    res['caller_graph_components'] = sorted(sorted(x for x in res['components_met'] if g.find(x) == g.find(y)) for y in {g.find(x) for x in res['components_met']})
    res['rank'] = c - len(res['caller_graph_components'])
    def tag(b):
        return 'row%d n=%d' % (rowset[b], (b - rows[rowset[b]][0]) // ROWS[rowset[b]][1]) if b in rowset else 'small'
    res['active_old*'] = [dict(b=b, where=tag(b), arms=arms[b]) for b in F['old*']]
    res['active_price*'] = [dict(d=b, where=tag(b), arms=arms[b]) for b in F['price*']]
    res['slice_closed_at_price*'] = not any(b % 2359296 == (w * 82) % 2359296 for b in F['price*'])
    # the Link bijection old* -> price*  (b -> d)
    links = []
    for b in F['old*']:
        d = link(b, callers, old, new, arms)
        back = link(d, callers, new, old, arms)
        links.append(dict(b=b, b_where=tag(b), d=d, d_where=tag(d), d_lt_b=d < b, back_is_b=(back == b),
                          d_active_old=(d in F['old*']), d_arms=arms[d], b_arms=arms[b],
                          d_depth=(None if d == w * 82 else v2(d - w * 82) - 5), d_mod_288=d % 288, d_on_parent_class=(d % 288 == (w * 82) % 288),
                          old_d_gt_old_b=old[d] > old[b], new_d_lt_new_b=new[d] < new[b]))
    res['links'] = links
    res['link_is_bijection'] = sorted(l['d'] for l in links) == sorted(F['price*'])
    # chain: unit prices on the rows; raise the current demand to L*b each time, follow it
    chains = []
    for b in F['old*'][:3]:
        cur = dict(old); e = b; ch = [e]; counts = []; trunc = False
        for _ in range(CHAIN):
            nxt = dict(cur); nxt[e] = L * e
            d = link(e, callers, cur, nxt, arms)
            cur = nxt; ch.append(d); counts.append(len(forest(callers, cur, arms)))
            e = d
            if d not in rowset: ch.pop(); counts.pop(); trunc = True; break
        ratios = sorted(b / a for a, b in zip(ch, ch[1:]))
        chains.append(dict(steps=len(ch) - 1, left_row_range=trunc, last=tag(ch[-1]), median_ratio=(ratios[len(ratios) // 2] if ratios else None), distinct=(len(set(ch)) == len(ch)), chain=ch, where=[tag(x) for x in ch], strictly_ascending=all(a < b for a, b in zip(ch, ch[1:])),
                           counts=counts, arms=[arms[x] for x in ch]))
    res['chains'] = chains
    # two-caller loop: the smallest pair of callers joining the same two components, both raised in turn
    return res

if __name__ == '__main__':
    NROW = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    MS = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
    fam = sys.argv[3] if len(sys.argv) > 3 else 'all'
    CH = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    out = {str(w): run(w, NROW, MS, CH, fam) for w in (5, -1)}
    json.dump(out, open('out_worlds_%s.json' % fam, 'w'), indent=1)
    for w, r in out.items():
        print('==== world', r['world'])
        for k in ('cycles', 'components_met', 'caller_graph_components', 'rank', 'active_count', 'Q_fail_small',
                  'Q_fail_parent_class_small', 'Q_fail_row_494', 'Q_fail_row_4778', 'slice_closed_at_price*',
                  'link_is_bijection'):
            print(k, r[k])
        print('active old*:', [(a['where'], a['arms']) for a in r['active_old*']])
        print('active price*:', [(a['d'], a['arms']) for a in r['active_price*']])
        for l in r['links']:
            print(' link', l['b_where'], l['b'], '->', l['d'], l['d_where'], 'd<b', l['d_lt_b'], 'back', l['back_is_b'],
                  'depth', l['d_depth'], 'old-inactive', not l['d_active_old'], 'old up', l['old_d_gt_old_b'], 'new down', l['new_d_lt_new_b'],
                  'parent class', l['d_on_parent_class'])
        for c in r['chains']:
            print(' chain', c['where'][:13], 'steps', c['steps'], 'last', c['last'], 'left row range (truncation)', c['left_row_range'], 'asc', c['strictly_ascending'], 'distinct', c['distinct'],
                  'median ratio %.4f' % c['median_ratio'], 'counts', sorted(set(c['counts'])))
