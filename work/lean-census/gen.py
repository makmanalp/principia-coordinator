import sys, json
sys.path.insert(0, '<repo>/work/kolpakov-b16')
import b16lib as L
exec(open('<repo>/work/lean-census/trace.py').read().split('for x in sel:')[0])
CH0 = set(range(28))
sel = json.load(open('<repo>/work/kolpakov-b16/selected.json'))
only = sys.argv[1:] and [int(x) for x in sys.argv[1:]]
chartlem, picks, trees = [], [], set()
for x in sel:
    node = x['node']
    if only and node not in only: continue
    r, M = x['chart']; segs = trace(46, r, M)
    steps = []; ea, em = r, M
    for sg in segs:
        k = sg[1]; a, m = ea, em; trees.add(k)
        if sg[0] == 'prior': ea, em = sg[8], sg[9]
        nm = 'c%d_%d_%d' % (node, k, len(steps))
        if sg[0] == 'prior':
            res = '.prior %d %d %d' % (sg[2], sg[8], sg[9]); nxt = sg[7]
        else:
            (c, s), fee = S.H[sg[2]]
            res = '.leaf %d %d %d %d %d %d' % (sg[2], c, s, fee, sg[7], sg[8]); nxt = None
            assert (sg[7], sg[8]) == (0, 1)
        chartlem.append('theorem %s : chart Row314CompFiveData.header prior%d tree%d root%d %d %d =\n    some (%s) := by\n  decide +kernel\n' % (nm, k, k, k, a, m, res))
        steps.append((nm, k, a, m, nxt, sg))
    (c, s), fee = S.H[node]
    body = ['theorem pick_%d (w : ℕ) : pick (%d + %d*w) =\n    some ⟨%d, ⟨⟨%d, %d⟩, %d⟩, w⟩ := by' % (node, r, M, node, c, s, fee)]
    body.append('  show take46 (%d + %d*w) = _' % (r, M))
    for (nm, k, a, m, nxt, sg) in steps:
        if nxt is not None:
            trees.add(nxt)
            body.append('  rw [show take%d (%d + %d*w) = take%d (%d + %d*w) from\n    (chart_sound (early := choices%d) %s w).trans (Landing.run_prior rfl w)]' % (k, a, m, nxt, sg[8], sg[9], k, nm))
        else:
            body.append('  rw [show take%d (%d + %d*w) = _ from chart_sound (early := choices%d) %s w]' % (k, a, m, k, nm))
            body.append('  simp only [Landing.run, Nat.zero_add, Nat.one_mul]')
    picks.append('\n'.join(body) + '\n')
t0 = sorted(t for t in trees if t in CH0); t1 = sorted(t for t in trees if t not in CH0)
opens = []
if t0: opens.append('open private %s from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0' % ' '.join('prior%d tree%d' % (t, t) for t in t0))
if t1: opens.append('open private %s from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1' % ' '.join('prior%d tree%d' % (t, t) for t in t1))
if t0: opens.append('open private %s from Collatz.Community.Ledger.Row314CompFiveLocateChapter0' % ' '.join('choices%d' % t for t in t0))
if t1: opens.append('open private %s from Collatz.Community.Ledger.Row314CompFiveLocateChapter1' % ' '.join('choices%d' % t for t in t1))
print('\n'.join(opens) + '\n')
print('\n'.join(chartlem)); print('\n'.join(picks))
