#!/usr/bin/env python3
"""Exact-integer replay of the same-cofactor cash theorem (Dingus127), Python stdlib.
Setting: T shortcut map, K = 196609, B = 10+144k, 243k+17 = 2^h w (w odd), E = h+2, delta >= 21.
Given a parity word W (string, first letter = first step of y) absorbed for the pair chain from
(delta, 3^delta - 1), let rho = the residue of y mod 2^t with word W.  For every h >= 81 and every odd w with
3^(E-delta) w = rho+1 (mod 2^t) and 2^h w = 17 (mod 243) this script checks, on actual integers:
  (a) T^4(4B-1) = T^2(9B-1) = U = 2^E w - 1
  (b) T^(4+E+t)(4B-1) = T^(E-delta+t)(U_delta),  U_delta = 2^(E-delta) w - 1
  (c) K*U_delta <= B                      (so `interval` labels U_delta under Below at a sparse B)
  (d) K*T^(h+4)(B) <= B                   (lower arm, Dingus126 Prop. 2)
  (e) whether B is in S through request ray 0: 4B-1 has no iterate in (0,4B-1) among T^0..T^L, L = bitlength(4B-1)
and a negative control: for w+2^t*243... replaced by a w outside the class, (b) is reported (it need not hold).
usage: verify.py WORD DELTA HMAX MEMBERS"""
import sys
K=196609
def T(n): return n>>1 if n&1==0 else (3*n+1)>>1
def Tn(n,j):
    for _ in range(j): n=T(n)
    return n
def residue_of_word(W):
    # y mod 2^t whose first t parities are W: standard lift
    a,b,r,m=1,0,0,1      # T^j(r + m*s) = (a*(r+m s)+b)/2^j ; keep the value v = T^j(r) and slope
    v=0; r=0; mod=1; num=1  # v = T^j(r), T^j(r+mod*s) = v + num*s
    for ch in W:
        want=int(ch)
        if v&1 != want:   # shift r by mod so that T^j flips parity (num is odd: a power of 3)
            r+=mod; v+=num
        v = v>>1 if v&1==0 else (3*v+1)>>1
        num = num if want==0 else 3*num
        mod*=2
        # after the step, T^{j+1}(r + mod*s) = v + num*s  (mod doubled, the /2 absorbed)
    return r, mod
def in_S_ray0(B):
    n=4*B-1
    if B<154: return False
    x=n
    for _ in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
def crt(r1,m1,r2,m2):
    # m1,m2 coprime
    t=((r2-r1)*pow(m1,-1,m2))%m2
    return r1+m1*t
def main():
    W=sys.argv[1]; delta=int(sys.argv[2]); HMAX=int(sys.argv[3]); MEM=int(sys.argv[4])
    t=len(W); rho,mod=residue_of_word(W)
    assert mod==1<<t
    # the word really is the parity word of rho
    x=rho+ (1<<t)*12345
    for ch in W:
        assert x&1==int(ch); x=T(x)
    # class identity on raw u: T^t(3^delta u - 1) = T^t(u-1) for u = rho+1 mod 2^t
    for m in range(1,40):
        u=rho+1+(m<<t)
        assert Tn(3**delta*u-1,t)==Tn(u-1,t), "class identity fails"
    # negative control on the class: neighbours
    bad=sum(1 for m in range(1,2000) if Tn(3**delta*(rho+1+2*m)-1,t)==Tn(rho+2*m,t))
    print(f"word length t={t}, delta={delta}, rho={rho}; class identity ok on 39 lifts; off-class even shifts merging by t: {bad}/1999")
    tot=0; inS=0; fails=0; hs=0
    for h in range(81,HMAX+1):
        E=h+2
        if E-delta<1: continue
        wr=((rho+1)*pow(3,-(E-delta),1<<t))%(1<<t)
        if wr&1==0: continue   # w must be odd (rho+1 odd always since y even... guard)
        w3=(17*pow(2,-h,243))%243
        w0=crt(wr,1<<t,w3,243)
        hs+=1
        for m in range(MEM):
            w=w0+m*243*(1<<t)
            k,rem=divmod((1<<h)*w-17,243); assert rem==0
            B=10+144*k; tot+=1
            U=(1<<E)*w-1; Ud=(1<<(E-delta))*w-1
            ok = Tn(4*B-1,4)==U and Tn(9*B-1,2)==U
            ok = ok and Tn(U,E+t)==Tn(Ud,E-delta+t)
            ok = ok and K*Ud<=B and 0<Ud<4*B-1
            ok = ok and K*Tn(B,h+4)<=B
            if not ok: fails+=1; print("FAIL",h,m)
            if in_S_ray0(B): inS+=1
    print(f"cells h=81..{HMAX}: {hs} heights, {tot} parents checked, failures {fails}, in S through ray 0: {inS}")
main()
