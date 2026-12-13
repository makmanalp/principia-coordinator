#!/usr/bin/env python3
"""Summarise probe9.sh output: per pool, classes closed / aborted, total leaves, nodes, deepest leaf.  Usage: python3 -I sumprobe.py LOG"""
import sys, re
from collections import defaultdict
S = defaultdict(lambda: [0, 0, 0, 0, 0, 0])
for l in open(sys.argv[1]):
    m = re.match(r'class (\d+) \(.*\) pool (\w+): (.*)', l)
    if not m: continue
    p, rest = m.group(2), m.group(3)
    if 'nodes' not in rest: continue
    s = S[p]; s[0] += 1
    if rest.startswith('ABORT'): s[2] += 1; continue
    lv, op, nd = [int(re.search(k + r' (\d+)', rest).group(1)) for k in ('leaves', 'open', 'nodes')]
    if op == 0: s[1] += 1
    s[3] += lv; s[4] += nd
    h = re.findall(r'(\d+):\d+', rest.split('hist')[1]); s[5] = max(s[5], max(map(int, h)) if h else 0)
for p, (n, c, a, lv, nd, dm) in S.items():
    print('%-3s classes %d closed %d aborted(budget) %d  leaves %d nodes %d deepest %d' % (p, n, c, a, lv, nd, dm))
