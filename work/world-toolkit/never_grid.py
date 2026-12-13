#!/usr/bin/env python3 -I
"""Control for the phase test on DreamingOfClouds' pool l9_m70 (Dingus43): the integer grid rho_h(t0) = u, u = -100..1,
h = 0, 1, with the line-nine arm labels rho_0 = 123808502879 + 3^24 t, rho_1 = 371425508633 + 3^25 t (forced normal
forms of B and 9B-1).  Their table lists the NEVER points of this grid; every other grid point closes in their engine.
Confusion matrix of our pool-wide phase test against that list.  usage: never_grid.py TABLE.tsv.gz POOL.tsv.gz A S"""
import gzip
import sys
from fractions import Fraction
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from wt import read_pool
from phase_cert import PWorld, split, edges_at, kconn, CYC

never = set()
for line in gzip.open(sys.argv[1], "rt"):
    w = line.split("\t")
    if w[0] == "l9_m70":
        h, u, q = map(int, w[1].split(","))
        if q == 1:
            never.add((h, u))
H = read_pool(sys.argv[2])
HS = [split(Y) + (Y,) for X, Y in H]
A, S = int(sys.argv[3]), int(sys.argv[4])
LAB = [(123808502879, 3 ** 24), (371425508633, 3 ** 25)]
m = {(a, b): 0 for a in (0, 1) for b in (0, 1)}
cyc_on_never = bad = 0
for h in (0, 1):
    for u in range(-100, 2):
        t = Fraction(u - LAB[h][0], LAB[h][1])
        W = PWorld(t.denominator)
        (a0, a1), edges = edges_at(W, t.denominator, t.numerator, A, S, H, HS)
        ph = kconn(edges, a0, a1) > len(H)
        m[(int((h, u) in never), int(ph))] += 1
        cyc_on_never += (h, u) in never and kconn(edges, a0, a1, CYC) > len(H)
        if ph != ((h, u) in never):
            print("DISAGREE h=%d u=%d t0=%s phase %s, listed NEVER %s" % (h, u, t, ph, (h, u) in never))
        sys.stdout.flush()
print("grid points %d; listed NEVER and phase fires %d; listed NEVER, phase silent %d; not listed (closes), phase fires %d; not listed, phase silent %d; cycle test fires on %d of the listed NEVER"
      % (sum(m.values()), m[(1, 1)], m[(1, 0)], m[(0, 1)], m[(0, 0)], cyc_on_never))
