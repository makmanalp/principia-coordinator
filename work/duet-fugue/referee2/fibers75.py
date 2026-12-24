"""Duet Fugue: listed words and fibers for blocks 5 (12122) and 7 (1212122), from the definitions.
Writes fib5.pkl / fib7.pkl: per fiber C: (size, z(C) code, sorted tuple of d_B mod 243 codes)."""
import pickle, sys, time
from collections import Counter
def triples(tags):
    s=set()
    for a in tags:
        for b in tags:
            for c in tags:
                for d in tags:
                    s.add((b-a,c-a,d-a))
    return sorted(s)
T12=triples((0,2,5)); T2=triples((0,1))
assert len(T12)==79 and len(T2)==15
U12=[(v[1]-3*v[0], v[2]-7*v[0]) for v in T12]
U2=[(v[1]-3*v[0], v[2]-7*v[0]) for v in T2]
def build(l):
    if l==5: coefs=(27,24,64); units=(U12,U12,U2); tB=8
    else: coefs=(243,216,192,512); units=(U12,U12,U12,U2); tB=11
    mod=3**l; inv=pow(pow(2,tB,243),-1,243)
    keys=[]
    t0=time.time()
    # partial sums over all but last unit
    parts=[(0,0)]
    for cf,U in zip(coefs[:-1],units[:-1]):
        parts=[(p0+cf*u0,p1+cf*u1) for (p0,p1) in parts for (u0,u1) in U]
    cl=coefs[-1]; last=[(cl*u0,cl*u1) for (u0,u1) in units[-1]]
    ap=keys.append
    for (p0,p1) in parts:
        for (q0,q1) in last:
            r0=p0+q0; r1=p1+q1
            c0,d0=r0%mod, r0//mod; c1,d1=r1%mod, r1//mod
            ap(((c0*mod+c1)*59049) + (d0%243)*243 + (d1%243))
    keys.sort()
    fib=[]; i=0; n=len(keys)
    while i<n:
        k=keys[i]//59049; j=i
        while j<n and keys[j]//59049==k: j+=1
        ds=tuple(x%59049 for x in keys[i:j])
        c0,c1=divmod(k,mod)
        z=((c0*inv)%243)*243+((c1*inv)%243)
        fib.append((j-i,z,ds)); i=j
    print("l=%d words=%d fibers=%d (%.1fs)"%(l,n,len(fib),time.time()-t0),file=sys.stderr)
    h=Counter(s for s,_,_ in fib); print("histogram",[h[s] for s in range(1,max(h)+1)],file=sys.stderr)
    return fib
for l in (5,7):
    f=build(l); pickle.dump(f,open("fib%d.pkl"%l,"wb"))
