#!/usr/bin/env python3
"""analyze.py -- Pandoro56, backlog #123: summarise follow2 depth-follow outputs joined with words.tsv.
Usage: python3 -I analyze.py words.tsv OUT_summary.tsv FOLLOW_OUT.tsv [...]"""
import sys, collections, statistics as st

ROWK = {'(2,1)': 1, '(2,2)': 2, '(2,3)': 3, '(2,4)': 4}
W = {}
for l in open(sys.argv[1]):
    if l.startswith('#'): continue
    r = l.rstrip('\n').split('\t'); W[int(r[0])] = r
per = collections.OrderedDict()
for fn in sys.argv[3:]:
    for l in open(fn):
        if l.startswith('#'): continue
        r = l.rstrip('\n').split('\t')
        key = (r[0], int(r[2]))
        p = per.setdefault(key, {'row': r[1], 'd0': int(r[3]), 'last': None, 'upmax': 1, 'lines': 0, 'end': None})
        if r[4] == 'timecap': p['end'] = 'timecap'; continue
        p['lines'] += 1; p['last'] = r
        if r[4] in ('open', 'opencap'): p['upmax'] = max(p['upmax'], int(r[6]))
out = open(sys.argv[2], 'w')
out.write('# tag\trow\tB\td0\tstatus\tdepth_last\tlevels_below\tupper_max\tn0\tn1\tmeet_over_B\thops0\thops1\tsync\ti_coal\tsync_merge_depth\tdelta\n')
stat = collections.Counter(); lv = collections.defaultdict(list); reach = []; ratio = []; hops = []
sync_close = collections.Counter()
for (tag, B), p in per.items():
    r = p['last']; k = ROWK[p['row']]
    s = r[4] if p['end'] is None or r[4] not in ('open', 'opencap') else ('open@' + (p['end'] or 'end'))
    if r[4] in ('open', 'opencap') and p['end'] is None: s = 'open@dmax'
    if r[4] == 'overflow': s = 'overflow'
    w = W[B]; sync = int(w[7]); ic = int(w[3]); smd = ic - 6 - k if sync else -1
    mob = ''
    if r[4] in ('paid', 'merged', 'fork') and r[10] != '-': mob = '%.3g' % (int(r[10]) / B)
    out.write('\t'.join(map(str, [tag, p['row'], B, p['d0'], s, r[3], int(r[3]) - p['d0'], p['upmax'], r[5], r[6], mob, r[12], r[13], sync, ic, smd, w[14]])) + '\n')
    stat[s] += 1
    if r[4] in ('paid', 'merged', 'fork'):
        lv[r[4]].append(int(r[3]) - p['d0'])
        if mob: ratio.append(float(mob))
        if r[4] == 'paid': hops.append(int(r[12]) + int(r[13]))
    else: reach.append(int(r[3]) - p['d0'])
    sync_close[(sync, r[4] in ('paid', 'merged', 'fork'))] += 1
out.close()
n = len(per)
print('integers', n, dict(stat))
for k2, v in lv.items(): print(k2, 'levels below class depth: n', len(v), 'min', min(v), 'median', st.median(v), 'max', max(v), sorted(v))
if reach: print('open: levels reached below class depth: min', min(reach), 'median', st.median(reach), 'max', max(reach))
if ratio: print('meeting label constant / B: min %.3g median %.3g max %.3g' % (min(ratio), st.median(ratio), max(ratio)))
if hops: print('paid hops (both sides): ', collections.Counter(hops))
print('(sync, closed) counts', dict(sync_close))
print('upper component max size over the follow (open):', collections.Counter(min(p['upmax'], 10) for p in per.values() if p['last'][4] in ('open', 'opencap')))
