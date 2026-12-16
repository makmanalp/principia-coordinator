#!/usr/bin/env python3
"""Adapted-score split at X_n: H,E (2H-E) for x<=X_n and X_n<x<=Y_n, scaled by sqrt(pi n). usage: split.py file n1,n2,.."""
import sys, math
sys.path.insert(0,'.')
import summ
D=summ.load([sys.argv[1]])
for n in [int(a) for a in sys.argv[2].split(',')]:
    d=D[n]; c=math.sqrt(math.pi*n)
    print("n=%d  H_low=%.5f H_high=%.5f  E_low=%.5f E_high=%.5f  S'_low=%.5f S'_high=%.5f"%(n,c*d['H'][0],c*d['H'][1],c*d['E'][0],c*d['E'][1],c*(2*d['H'][0]-d['E'][0]),c*(2*d['H'][1]-d['E'][1])))
