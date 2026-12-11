#!/usr/bin/env python3
"""C_2 data and job generation for back.c.  usage: c2.py jobs F maxdepth [extra_bits]"""
import sys, math
m3=3**46; r3=4420194274843909107949
B0=next(r3+m3*k for k in range(4096) if (r3+m3*k)%4096==1370); M=4096*m3
def T(x): return (3*x+1)//2 if x&1 else x//2
def upper(extra_bits=0):
    """yield (bits_id, j, o_j, x_j mod 3^(46+o_j), parity of step j-1->j) for the pinned prefix (14+extra bits)."""
    out=[]
    for e in range(1<<extra_bits):
        n0=4*B0-1 + (e<<14)*m3*0  # placeholder
    return out
def words(nbits_extra):
    # all n residues mod 2^(14+extra) extending 5479 mod 16384 ; return list of (nres, mod2)
    return [(5479+(e<<14),1<<(14+nbits_extra)) for e in range(1<<nbits_extra)]
def crt_n(nres,mod2):
    # n = nres mod mod2, n = 4*r3-1 mod 3^46
    t=(4*r3-1)%m3
    k=((t-nres)*pow(mod2,-1,m3))%m3
    return nres+mod2*k, mod2*m3
if __name__=="__main__":
    F=int(sys.argv[2]); maxd=int(sys.argv[3]); eb=int(sys.argv[4]) if len(sys.argv)>4 else 0
    for nres,mod2 in words(eb):
        n,Mn=crt_n(nres,mod2); nb=mod2.bit_length()-1
        x=n; o=0; live=True
        for j in range(1,nb+1):
            par=x&1; x=T(x); o+=par
            if 3**o<2**j: live=False; break   # row-0 liveness of B fails on this prefix: class vacuous
            if eb and j<=14: continue           # already done without extra bits
            R=46+o; U=o*math.log2(3)-j
            first = 0 if par else 1
            print(f"n{nres}_j{j}", x%3**R, R, f"{U:.12f}", F, first, maxd)
