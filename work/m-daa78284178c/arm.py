"""Single-arm exact search on affine forms x(t)=p+q*t over the class k=r+3^n t.
B(t)=10+144r+144*3^n t.  cost = ternary digits n.  K=196609
W=32.
Edges (uniform in t>=0): D x->2x; H x->x/2; O x->(3x+1)/2; I x->(2x-1)/3;
gate down x=9c-1 -> c (c=10 mod 144, c<B); gate up c->9c-1 (c=10 mod 144, c<B).
Digit edges: refine t=s+3t' when it enables I (unique s), or the gate congruence.
State: (p,q,r,n,path)."""
import sys, heapq
from fractions import Fraction
K=196609
W=32
def search(arm, maxn, rcap, beam, gates=True, fixed=None, verbose=True, collect=None, follow=None):
    # fixed=(r0,n0): start already inside class r0 mod 3^n0
    r0,n0 = fixed if fixed else (0,0)
    B0=(10+144*r0, 144*3**n0)
    start = B0 if arm=='L' else (9*B0[0]-1, 9*B0[1])
    levels={n0:{(start[0],start[1],r0):''}}
    best={}
    for n in range(n0,maxn+1):
        if n not in levels: continue
        qB=144*3**n
        seen=dict(levels[n]); stack=list(seen.items())
        rc=min(rcap, W*min(st[1] for st in seen)/qB)
        def push(m,st,path):
            if m==n+1 and follow and n<follow[1] and (st[2]//3**n)%3 != (follow[0]//3**n)%3: return
            if m==n:
                if st not in seen: seen[st]=path; stack.append((st,path))
            else:
                levels.setdefault(m,{}).setdefault(st,path)
        while stack:
            (p,q,r),path=stack.pop()
            pB=10+144*r
            ratio=q/qB
            # uniform edges
            if ratio*2<=rc: push(n,(2*p,2*q,r),path+'D')
            if p%2==0 and q%2==0: push(n,(p//2,q//2,r),path+'H')
            if p%2==1 and q%2==0 and ratio*1.5<=rc: push(n,((3*p+1)//2,3*q//2,r),path+'O')
            if q%3==0 and p%3==2: push(n,((2*p-1)//3,2*q//3,r),path+'I')
            if gates:
                if q%1296==0 and p%1296==89:
                    c=((p+1)//9,q//9)
                    if c[1]<=qB and c[0]<pB: push(n,(c[0],c[1],r),path+'G')
                if q%144==0 and p%144==10 and q<=qB and p<pB and ratio*9<=rc:
                    push(n,(9*p-1,9*q,r),path+'U')
            # digit edges
            if q%3!=0 and n<maxn:
                s=((2-p)*pow(q,-1,3))%3
                push(n+1,(p+q*s,3*q,r+s*3**n),path+str(s))
            if gates and q%16==0 and p%16==9 and q<9*qB:
                # need p+q t = 8 mod 81 : refine digit by digit only if consistent
                v=0;qq=q
                while qq%3==0 and v<4: qq//=3; v+=1
                if v<4 and (p-89)%(3**v)==0:
                    s=(((89-p)//3**v)*pow(q//3**v,-1,3))%3
                    if n<maxn: push(n+1,(p+q*s,3*q,r+s*3**n),path+str(s))
            if gates and q%16==0 and p%16==10 and q<qB:
                v=0;qq=q
                while qq%3==0 and v<2: qq//=3; v+=1
                if v<2 and (p-10)%(3**v)==0:
                    s=(((10-p)//3**v)*pow(q//3**v,-1,3))%3
                    if n<maxn: push(n+1,(p+q*s,3*q,r+s*3**n),path+str(s))
        # stats
        items=sorted(seen.items(), key=lambda kv: Fraction(kv[0][1],qB))
        (p,q,r),path=items[0]
        best[n]=(Fraction(q,qB),p,q,r,path)
        lab=[(st,pa) for st,pa in items if K*st[1]<=qB and K*st[0]<=10+144*st[2] and st[0]>0]
        if verbose: print(n,len(seen),'best ratio %.4g'%(q/qB),'labels',len(lab),flush=True)
        if lab and collect is not None:
            collect.setdefault(n,[]).extend(lab)
        elif lab: return n,lab,best
        # beam for next level: keep best by ratio
        nxt=levels.get(n+1)
        if nxt and len(nxt)>beam:
            qn=144*3**(n+1)
            keep=sorted(nxt.items(), key=lambda kv: kv[0][1])[:beam]
            levels[n+1]=dict(keep)
        del levels[n]
    return None,[],best
if __name__=='__main__':
    arm=sys.argv[1]; gates=sys.argv[2]=='g'; maxn=int(sys.argv[3]); rcap=float(sys.argv[4]); beam=int(sys.argv[5]); W=float(sys.argv[6]) if len(sys.argv)>6 else 32
    n,lab,best=search(arm,maxn,rcap,beam,gates)
    print('first label level',n,'count',len(lab))
    for (p,q,r),path in lab[:5]:
        print(' r=%d ratio=%.4g\n  path=%s'%(r,q/(144*3**n),path))
