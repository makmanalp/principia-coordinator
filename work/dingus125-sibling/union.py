#!/usr/bin/env python3
"""Union over siblings delta=1..D of equal-clock post-peak coalescence, driven by the parity word of the
top peak x = 3^E w - 1 (even).  For each word of x of length b: is some pair (x_delta, x), x_delta=3^(E-delta)w-1,
merged within b steps?  Exact counts over the 2^(b-1) words (first letter forced even).
Also replays sample classes on real (2;1,4) parents.  usage: union.py B D [replay]"""
import sys, random
sys.setrecursionlimit(10000)
def step(d,c):
    if c % 2 == 0:
        return (d, c//2), (d, (3*c+1-3**d)//2)
    ev = (d+1, (3*c+1)//2)
    od = (d-1, (c-3**(d-1))//2) if d >= 1 else (1, (1-3*c)//2)
    return ev, od
def T(n): return n//2 if n%2==0 else (3*n+1)//2
B=int(sys.argv[1]); D=int(sys.argv[2]); REPLAY = len(sys.argv)>3
first=[0]*(B+1)          # first[t] = number of words (weighted to length B) first covered at time t
perdelta=[0]*(D+1)
samples=[]
def rec(t, word, states):
    # states: list of (d,c) or None (merged) per delta
    if any(s is None for s in states):
        first[t]+= 1<<(B-t)
        for i,s in enumerate(states):
            if s is None: perdelta[i+1]+=1<<(B-t)
        if len(samples)<4000 and random.random()<0.02+ (0.5 if t>6 else 0):
            samples.append((word, t, [i+1 for i,s in enumerate(states) if s is None]))
        return
    if t==B: return
    for pz in ((0,) if t==0 else (0,1)):
        new=[]
        for (d,c,xhi) in states:
            # xhi: the top peak x currently plays the role z (=3^d*y+c); else it plays y
            py = (pz if c%2==0 else 1-pz) if xhi else pz
            ev,od = step(d,c)
            s = od if py else ev
            if d==0 and c%2 and py: xhi = not xhi      # roles swap
            new.append(None if s==(0,0) else (s[0],s[1],xhi))
        rec(t+1, word+(pz,), new)
random.seed(1)
rec(0, (), [(dl, 3**dl-1, True) for dl in range(1,D+1)])
tot=0
print("b  newly_covered  cumulative_fraction   (fractions of odd w mod 2^b, any E)")
for t in range(1,B+1):
    tot+=first[t]
    if first[t] or t==B: print(t, first[t]/2**(B-1), tot/2**(B-1))
print("per-delta coverage at b=%d (first-cover attribution only, see README):"%B, [perdelta[i]/2**(B-1) for i in range(1,D+1)])
if REPLAY:
    # replay on real (2;1,4) parents: B0=10+144k, 243k+17=2^h w, U=T^4(4B0-1)=2^(h+2)w-1, E=h+2.
    # word = parity word of x=3^E w-1 of length t  ->  x mod 2^t fixed -> w mod 2^t fixed.
    ok=bad=0; smember=0
    for (word,t,dls) in samples:
        # residue of x mod 2^t from the word: lift bit by bit
        r=0
        for L in range(1,t+1):
            for cand in (r, r+(1<<(L-1))):
                v=cand; good=True
                for j in range(L):
                    if v%2!=word[j]: good=False;break
                    v=T(v)
                if good: r=cand;break
            else: raise SystemExit("no lift")
        for h in random.sample(range(3,400),3):
            E=h+2
            wres=((r+1)*pow(3,-E,1<<t))%(1<<t)          # w mod 2^t
            # need 2^h w = 17 mod 243 and w = wres mod 2^t, w odd
            w3=(17*pow(2,-h,243))%243
            m=1<<t
            w=(wres + m*(((w3-wres)*pow(m,-1,243))%243))
            for extra in (0,1,5):
                ww=w+extra*m*243
                if ww%2==0: continue
                k,rem=divmod((1<<h)*ww-17,243); assert rem==0 and k>=0
                B0=10+144*k; src=4*B0-1
                a=src
                for _ in range(4): a=T(a)
                assert a==(1<<E)*ww-1
                for _ in range(E+t): a=T(a)
                dl=dls[0]; sib=(1<<(E-dl))*ww-1
                s=sib
                for _ in range(E-dl+t): s=T(s)
                if a==s and 0<sib<src: ok+=1
                else: bad+=1
                if ww.bit_length() <= 0.585*h: smember+=1
    print("replay on (2;1,4) parents: ok=%d bad=%d (members with bitlen(w)<=0.585h: %d)"%(ok,bad,smember))
