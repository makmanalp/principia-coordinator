# compare vj.c statuses with work/vjmap/out/*.tsv (engine.py), class by class
import sys
for tag, row in (('21','(2,1)'),('22','(2,2)'),('23','(2,3)'),('24','(2,4)')):
    ref = {}
    for line in open('../vjmap/out/%s.tsv' % tag):
        if line.startswith('#'): continue
        p = line.rstrip('\n').split('\t'); ref[(int(p[1]), int(p[2]))] = p[5]
    mine = {}
    for fn in ('out/v%s.paid.tsv' % tag, 'out/v%s.open.tsv' % tag):
        for line in open(fn):
            if line.startswith('#'): continue
            p = line.rstrip('\n').split('\t'); mine[(int(p[1]), int(p[2]))] = p[3]
    both = [k for k in ref if k in mine]
    bad = [(k, ref[k], mine[k]) for k in both if ref[k] != mine[k] and ref[k] != 'open-timeout']
    closed_ref = [k for k in ref if not ref[k].startswith('open')]
    miss = [k for k in closed_ref if k not in mine]
    print(row, 'ref classes', len(ref), 'compared', len(both), 'mismatch', len(bad), bad[:5], 'ref-closed missing in mine', len(miss))
