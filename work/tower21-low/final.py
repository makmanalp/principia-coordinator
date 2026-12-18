#!/usr/bin/env python3
"""Dingus135: the certificate table for cells 7..18, sibling rays, exact S-content of the landed classes, replays.
usage: final.py [identities-out.txt]"""
import sys, math
from tl import *
rays = load_rays(); L3 = math.log2(3)
# (h, s, R): landed classes (9, 10, 15) and the shortest certified class found by survey.py (seed 2, 40000 X, 90 letters)
CLS = [(7, 20, 630563), (8, 24, 9674531), (9, 24, 16210123), (10, 24, 13908171), (11, 30, 960575691), (12, 29, 159834727),
       (13, 31, 1684451579), (14, 55, 13284405127795279), (15, 52, 62793962168989), (16, 50, 756949867087639),
       (17, 41, 183271732539), (18, 41, 413341942619)]
LANDED = {7: (24, 15077155), 9: (24, 16210123), 10: (24, 13908171), 15: (52, 62793962168989)}
print("== sibling rays: 2^(delta+2) (n+1) = 27 c + 2, i.e. source = U_delta = 2^(h+2-delta) w - 1")
sib = {}
for (i, sb, ss, kp, d, al, d3, sg, v) in rays:
    pb = 10 + 144 * kp; ps = 144 * d
    for dl in range(0, 40):
        if (ss << (dl + 2)) == 27 * ps and ((sb + 1) << (dl + 2)) == 27 * pb + 2:
            hmin = v2(243 * kp + 17); sib[i] = dl
            print("   ray %5d level %2d  parents k = %d mod 2^%d (243k+17 = 2^%d * %s)  source %d + %d t" % (i, dl, kp % (1 << al), al, hmin, 'odd' if al > hmin else 'any', sb, ss))
print("== certificate table")
print(" h | s | R | merge clock | replay | ray | relation | level | a | odd in prefix | end reserve bits | C | r | g | members on ray | first members in S (of 40 on the ray)")
idrows = []
for (h, s, R) in CLS:
    m, e, D = cell(h); assert meet(h, R + (977 << s), s) == s and replay(h, s, R, 5)
    cs = certs(h, s, R, rays); c = min(cs, key=lambda c: (c['a'], c['ray']))
    i = c['ray']; g0 = math.gcd(c['ps'], c['ss']); rel = "%d n = %d c %+d" % (c['ps'] // g0, c['ss'] // g0, (c['ps'] * c['sb'] - c['ss'] * c['pb']) // g0)
    v = c['v']; C = (3 * v - 1).bit_length(); r = 0
    while 2 ** (r + 1 + C) > 3 ** (r + 1): r += 1
    assert c['N'] + 2 * (1 << c['a']) * v <= 1 << (c['a'] + C)
    rho = (v * c['ps'] // c['ss'] + 1).bit_length() + 1; g = c['a'] + r + rho + 7
    # members on the ray and in S
    k0, w0 = k_class(h, s, R); ins = []
    for q in range(40):
        t = c['t0'] + q * c['M']; n = c['sb'] + c['ss'] * t; B = c['pb'] + c['ps'] * t
        assert (B - 10) % 144 == 0 and ((B - 10) // 144 - k0) % (1 << (h + s)) == 0
        if survives(n): ins.append(q)
    d3 = (c['ps'] // 144); 
    while d3 % 2 == 0: d3 //= 2
    print("%2d | %d | %d | %d | OK | %d | %s | %s | %d | %d | %.2f | %d | %d | %d | 1/%d | %d: %s" % (h, s, R, h + 4 + s, i, rel, sib.get(i, '-'), c['a'], c['odd'],
          c['odd'] * L3 - c['a'], C, r, g, d3, len(ins), ins[:8]), " all cert rays:", [x['ray'] for x in cs])
    k = k0; B = 10 + 144 * k; idrows.append("%d %d %d %d %d %d" % (B, 144 << (h + s), h + 4 + s, 9 * B - 1, 1296 << (h + s), h + 4 + s))
print("== exact S-content of the landed classes (cert rays; members in S through the other rays, complete list)")
for h, (s, R) in sorted(LANDED.items()):
    cert, fin = s_content(h, s, R, rays); print("   h=%d s=%d R=%d: cert rays %s; finite list %s" % (h, s, R, cert, fin))
if len(sys.argv) > 1:
    open(sys.argv[1], 'w').write("# Dingus135: arm-merge classes of cells 7..18 certified against S: B, stride, clock, 9B-1, stride, clock\n" + "\n".join(idrows) + "\n")
