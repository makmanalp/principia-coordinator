"""Upper count of thin rows per exact depth: for each (caller f, gate g) pair, the number of CheapSix tickets met by
the caller ray f (2-adic and 3-adic compatibility only; RShield and pruning not applied)."""
import sys, json
sys.path.insert(0, 'work/shield-screen')
import member
from apset import v
from math import gcd
from collections import defaultdict
tick = defaultdict(list)
for r, m in member.CHEAP_ITEMS: tick[m].append(r)
cache = {}
def count(f0, f1):
    key = (f0, f1)
    if key not in cache:
        n = 0
        for m, rs in tick.items():
            d = gcd(f1, m); x = f0 % d
            n += sum(1 for r in rs if r % d == x)
        cache[key] = n
    return cache[key]
tot = defaultdict(int); gates = defaultdict(int)
for line in list(open('work/depth-law/gates_by_depth.tsv'))[1:]:
    dep, book, i, g0, g1, f0, f1, a = line.split('\t')
    c = count(int(f0), int(f1)); tot[dep] += c; gates[dep] += 1
out = {d: [gates[d], tot[d]] for d in tot}
for d in sorted(out, key=lambda x: -int(x) if x != 'through' else -99): print(d, 'pairs', out[d][0], 'ticket matches', out[d][1], 'per pair %.0f' % (out[d][1] / out[d][0]))
print('total', sum(x[1] for x in out.values()))
json.dump(out, open('work/depth-law/out_tickets_per_depth.json', 'w'))
