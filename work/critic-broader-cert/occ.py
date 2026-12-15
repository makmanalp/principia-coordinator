# occ.py (Dingus112, 15 Dec 2026): exact check of the small-gap occupation steps (2)-(3) of n-19748c9459.
# World (M,d): T(y)=y/2 (even), (M*y+d)/2 (odd).  Two forms a1*w+b1, a2*w+b2 with odd slopes; w runs over all
# residues mod 2^N (w = 2^N + r), so the first N parities of both paths are functions of fair bits.
# h_t = (#odd steps of path 1 before t) - (#odd steps of path 2 before t);  I_t = 1 iff the two parities at step t differ.
# Checks, all in exact integers:
#  (A) identity (2): for every z,  sum_t #{w: h_t=z, I_t=1} == sum_w (|h_N - z| - |z|)
#  (B) sum_w |h_N| <= 2^N sqrt(N)
#  (C) congruence count: given the past (w mod 2^t), the number of extensions whose next r parities agree is
#      0 or 2^(N-t-r+min(v,r)), v = v_2(a1*M^max(h,0) - a2*M^max(-h,0))   (v = infinity if that is zero)
#  (D) occupation: mean #{t<N: |h_t|<=G}
import sys, math
def v2(n):
    if n==0: return 10**9
    n=abs(n); v=0
    while n%2==0: n//=2; v+=1
    return v
def run(M,d,f1,f2,N,rmax=8,G=2):
    a1,b1=f1; a2,b2=f2
    lhs={}; sumabs=0; hN_hist={}
    occ=0; zero_slope_prefixes=0; nprefix=0; bad=0; cong_checks=0; ext_checked=0
    cnt={}   # (t, prefix) -> [h_t, counts r=1..rmax]
    for r0 in range(1<<N):
        w=(1<<N)+r0
        y1=a1*w+b1; y2=a2*w+b2
        h=0; hs=[]; Is=[]
        for t in range(N):
            p1=y1&1; p2=y2&1
            hs.append(h); Is.append(p1^p2)
            y1=(M*y1+d)//2 if p1 else y1//2
            y2=(M*y2+d)//2 if p2 else y2//2
            h+=p1-p2
        for t in range(N):
            if Is[t]: lhs[hs[t]]=lhs.get(hs[t],0)+1
            if abs(hs[t])<=G: occ+=1
        sumabs+=abs(h); hN_hist[h]=hN_hist.get(h,0)+1
        # run lengths
        R=0; runs=[0]*N
        for t in range(N-1,-1,-1):
            R = R+1 if Is[t]==0 else 0
            runs[t]=R
        for t in range(N):
            key=(t, r0 & ((1<<t)-1))
            e=cnt.get(key)
            if e is None: e=[hs[t]]+[0]*rmax; cnt[key]=e
            for r in range(1,min(rmax,N-t)+1):
                if runs[t]>=r: e[r]+=1
    okA=True
    zs=set(lhs)|set(range(-N,N+1))
    for z in zs:
        rhs=sum(c*(abs(hh-z)-abs(z)) for hh,c in hN_hist.items())
        if rhs!=lhs.get(z,0): okA=False
    okB = sumabs*sumabs <= (1<<(2*N))*N
    for (t,pre),e in cnt.items():
        hh=e[0]; v=v2(a1*M**max(hh,0)-a2*M**max(-hh,0)); nprefix+=1
        if v>=10**9: zero_slope_prefixes+=1
        for r in range(1,min(rmax,N-t)+1):
            cong_checks+=1; ext_checked+=1<<(N-t)
            allowed={0, 1<<(N-t-r+min(v,r))}
            if e[r] not in allowed: bad+=1
    print("world %dx%+d forms %s,%s N=%d: (A) identity (2) %s for %d values of z; (B) E|h_N|=%.4f <= sqrt N=%.4f %s; (C) %d congruence counts over %d extensions, %d violations, zero-slope prefixes %d of %d; (D) mean #{t<N:|h_t|<=%d} = %.3f"%(
        M,d,f1,f2,N,"holds" if okA else "FAILS",len(zs),sumabs/(1<<N),math.sqrt(N),"ok" if okB else "FAILS",cong_checks,ext_checked,bad,zero_slope_prefixes,nprefix,G,occ/(1<<N)))
if __name__=="__main__":
    N=int(sys.argv[1]) if len(sys.argv)>1 else 12
    pairs=[((1,0),(5,1)),((1,0),(7,-2)),((5,1),(7,-2)),((5,1),(25,3)),((1,0),(3,1)),((1,1),(3,2))]
    for (M,d) in [(3,1),(3,-1),(3,5),(5,1)]:
        for f1,f2 in pairs:
            run(M,d,f1,f2,N)
