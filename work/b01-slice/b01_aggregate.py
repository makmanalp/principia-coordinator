#!/usr/bin/env python3
"""Add up b01_forest summaries (stderr files of disjoint prefixes that tile all r) and print the exact tally.
usage: python3 -I b01_aggregate.py H SUMMARY...   """
import sys, re
H = int(sys.argv[1]); minimal = {}; openH = open29 = 0; bad = [0, 0]
for p in sys.argv[2:]:
    for line in open(p):
        m = re.match(r'minimal\[(\d+)\] (\d+)', line)
        if m: minimal[int(m.group(1))] = minimal.get(int(m.group(1)), 0)+int(m.group(2))
        m = re.match(r'open at (\d+): (\d+)', line)
        if m and int(m.group(1)) == H: openH += int(m.group(2))
        elif m and int(m.group(1)) == 29: open29 += int(m.group(2))
        m = re.match(r'mask compare at 29: paid-here-not-in-mask (\d+), in-mask-not-paid-here (\d+)', line)
        if m: bad[0] += int(m.group(1)); bad[1] += int(m.group(2))
        m = re.match(r'prefix r=\d+ mod 2\^(\d+) already paid at clock (\d+)', line)
        if m: raise SystemExit('a prefix was already paid; use prefixes that are open')
paid29 = sum(c << (29-h) for h, c in minimal.items() if h <= 29)
print('paid at clock <= 29 (classes mod 2^29):', paid29, ' open at 29:', open29, ' sum = 2^29:', paid29+open29 == 1 << 29)
print('mask compare, all 2^29 classes: paid-here-not-in-mask %d, in-mask-not-paid-here %d' % tuple(bad))
tot = 0
for h in range(30, H+1):
    c = minimal.get(h, 0); tot += c << (H-h)
    print('clock %d: %d new minimal classes mod 2^%d  (= %d classes mod 2^%d)' % (h, c, h, c << (H-h), H))
print('new at clocks 30..%d: %d classes mod 2^%d;  still open: %d;  check new + open = open29 * 2^%d: %s' % (H, tot, H, openH, H-29, tot+openH == open29 << (H-29)))
print('open fraction of all classes at clock %d: %.6f   of the 29-clock complement: %.6f' % (H, openH/2**H, openH/(open29 << (H-29))))
