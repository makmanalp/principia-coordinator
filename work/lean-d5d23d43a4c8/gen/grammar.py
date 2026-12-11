#!/usr/bin/env python3
"""Build a pair grammar for the even-cover words. usage: grammar.py rows.tsv thresh W S out.json"""
import sys, json, collections
sys.path.insert(0, '<scratch>/gen')
from model import LETTERS, CH, compose, leaf_ok

rows = [(int(a), int(b), w) for a, b, w in (l.split() for l in open(sys.argv[1]))]
thresh, W, S = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
LIM = 1 << W
laws = dict(LETTERS)
rules = {}       # sym -> (l, r)
pairsym = {}
nxt = 9
distinct = sorted(set(w for _, _, w in rows))
words = [[CH[c] for c in w] for w in distinct]
bad = set()


def mk(p):
    global nxt
    if p in pairsym:
        return pairsym[p]
    if p in bad:
        return None
    law = compose(laws[p[0]], laws[p[1]])
    if law is None or max(law) >= LIM:
        bad.add(p)
        return None
    s = nxt; nxt += 1
    laws[s] = law; rules[s] = p; pairsym[p] = s
    return s


def replace(cands):
    global words
    out = []
    for w in words:
        i = 0; nw = []
        while i < len(w):
            if i + 1 < len(w) and (w[i], w[i + 1]) in cands:
                r = cands[(w[i], w[i + 1])]
                if i + 2 < len(w) and (w[i + 1], w[i + 2]) in cands and cands[(w[i + 1], w[i + 2])] < r:
                    nw.append(w[i]); i += 1; continue
                s = mk((w[i], w[i + 1]))
                if s is not None:
                    nw.append(s); i += 2; continue
            nw.append(w[i]); i += 1
        out.append(nw)
    words = out


rnd = 0
while True:
    cnt = collections.Counter()
    for w in words:
        for i in range(len(w) - 1):
            p = (w[i], w[i + 1])
            if p not in bad:
                cnt[p] += 1
    top = [p for p, c in cnt.most_common(400) if c >= thresh]
    if not top:
        break
    replace({p: i for i, p in enumerate(top)})
    rnd += 1
# force long words down to S symbols
for _ in range(40):
    longw = [w for w in words if len(w) > S]
    if not longw:
        break
    cnt = collections.Counter()
    for w in longw:
        for i in range(len(w) - 1):
            p = (w[i], w[i + 1])
            if p not in bad:
                cnt[p] += 1
    old = words
    keep = [w for w in words if len(w) <= S]
    words = longw
    replace({p: i for i, p in enumerate(p for p, _ in cnt.most_common())})
    words = keep + words
dmap = {}
# recompute mapping word->syms by re-encoding with final grammar order: simpler, re-run encoding greedily
# (we kept order except in forcing step), so rebuild via expansion
def expand(s):
    if s < 9:
        return 'HDOIGRAJ'[s - 1]
    l, r = rules[s]
    return expand(l) + expand(r)
for w in words:
    dmap[''.join(expand(x) for x in w)] = w
assert set(dmap) == set(distinct), (len(dmap), len(distinct))
fail = [(r, h) for r, h, w in rows if not leaf_ok(laws, dmap[w], r, h)]
lens = [len(dmap[w]) for _, _, w in rows]
print('rounds', rnd, 'rules', len(rules), 'maxsym', max(lens), 'rowsyms', sum(lens),
      'distinct syms', sum(len(v) for v in dmap.values()), 'fail', len(fail),
      'maxfield bits', max(max(v) for v in laws.values()).bit_length())
json.dump({'rules': {str(k): v for k, v in rules.items()}, 'laws': {str(k): v for k, v in laws.items()},
           'words': dmap, 'fail': fail}, open(sys.argv[5], 'w'))
