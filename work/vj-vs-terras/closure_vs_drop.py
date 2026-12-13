#!/usr/bin/env python3
"""Among the classes examined at depth d (children of open classes of depth d-1), closure rate by helpers
(merged/paid/fork, grammar G0) split by whether each arm has formally dropped (324 for B, 2916 for 9B-1).
Tests whether helper closure is a disguised drop.  Reuses compare.py; exact levels only."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compare as C
print('# row\tdepth\tcat(lowerND,upperND)\texamined\tclosed\trate')
for k in (1, 2, 3, 4):
    closed, opn = C.load(k)
    for d in range(12, C.EXACT[k] + 1):
        par = set(opn[d-1]) if d-1 >= 12 else None
        if par is None: continue
        ex = [r for p in par for r in (p, p + (1 << (d-1)))]
        info = C.sets_at(k, d, ex); cnt = {}
        for r in ex:
            key = (info[r][2], info[r][3]); c = cnt.setdefault(key, [0, 0]); c[0] += 1; c[1] += r in closed.get(d, set())
        for key in sorted(cnt):
            e, c = cnt[key]; print('(2,%d)\t%d\t%d%d\t%d\t%d\t%.4f' % (k, d, key[0], key[1], e, c, c / e))
