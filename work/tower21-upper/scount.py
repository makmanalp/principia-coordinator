#!/usr/bin/env python3
"""Dingus134: ray-0 membership (n = 4B-1 has no iterate below itself among T^0..T^size(n)) on the new jump classes,
and on self-descent classes. Our reading of `drops` for ray 0 only (as in n-3b6c096405); other request rays not tested.
usage: scount.py [MEMBERS=2000]"""
import sys, json, random
from chain import T, P3
K = 196609
def in_s0(B):
    n = 4 * B - 1; x = n
    for _ in range(n.bit_length()):
        x = T(x)
        if x < n: return False
    return True
def members(h, r, t, d, M):
    E = h + 2; wr = (r * pow(P3[E - d], -1, 1 << t)) % (1 << t); w3 = (17 * pow(2, -h, 243)) % 243
    w0 = wr + (1 << t) * (((w3 - wr) * pow(1 << t, -1, 243)) % 243)
    for m in range(M):
        w = w0 + m * (243 << t)
        yield w, 10 + 144 * (((1 << h) * w - 17) // 243)
M = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
W = json.load(open("words.json"))
print("jump classes: members in S (ray 0) among the first %d members" % M)
for d in sorted(W, key=int):
    c = W[d]
    print("  delta=%s t=%d: " % (d, c["t"]) + '  '.join("h=%d: %d" % (h, sum(in_s0(B) for _, B in members(h, c["r"], c["t"], int(d), M))) for h in (60, 70, 77, 78, 100, 150)))
# self-descent classes: sample w, find the first t at which the upper arm cashes by the value test on the class of w mod 2^t
rng = random.Random(5)
print("self-descent classes at h=77 (class of w mod 2^t, t = first cashing letter): members in S (ray 0), index of the last one")
tot = []; 
for trial in range(12):
    h = 77; E = h + 2
    w = rng.getrandbits(900) | 1
    x = P3[E] * w - 1; j = 0; t = 0
    while 27 * K * 3 ** (E + j) > 2 ** (h + 4 + t): j += x & 1; x = T(x); t += 1
    r = w % (1 << t); cls = list(members(h, 0, 1, 0, 0))
    w3 = (17 * pow(2, -h, 243)) % 243
    w0 = r + (1 << t) * (((w3 - r) * pow(1 << t, -1, 243)) % 243)
    ins = []
    for m in range(64):
        wm = w0 + m * (243 << t)
        B = 10 + 144 * (((1 << h) * wm - 17) // 243)
        if in_s0(B): ins.append(m)
    tot.append((t, len(ins), max(ins) if ins else -1))
print("  (t, members in S among the first 64, largest index): " + ' '.join(str(x) for x in tot))
