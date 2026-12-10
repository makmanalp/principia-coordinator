import sys,random
sys.path.insert(0,'<repo>/work/audit-R3')
from decode import load
rays=load('<repo>/work/audit-R3/lean/TriplingMersenneSupport.lean')
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def it(x,n):
    for _ in range(n): x=T(x)
    return x
def live_rows(c):
    out=[]
    if c%144!=10: return out
    for i,(sb,ss,pb,ps) in enumerate(rays):
        if ps>0 and pb<=c and (c-pb)%ps==0:
            t=(c-pb)//ps; n=sb+ss*t; x=n; drop=None
            for f in range(n.bit_length()+1):   # drops n (size n) n : checks x_0..x_size
                if 0<x<n: drop=f;break
                x=T(x)
            out.append((i,drop))
    return out
if __name__=='__main__':
    sols=[(25,336459935,431641847),(25,752461247,965326709),(25,618427631,793376021)]
    for q,x,y in sols:
        j0=(x-2)//27;a0=(y-2)//27
        print('sol',q,'j0',j0,'a0',a0,'a0 mod 3^9',a0%19683)
        for s in [0,1,2,3,5,10**3,10**6+7,random.getrandbits(60),random.getrandbits(200)]:
            j=j0+2**q*s;a=a0+3**16*s;c=10+144*j;B=10+144*a
            assert it(c,q+4)==it(9*B-1,4) and it(9*c-1,q+4)==it(B,4) and c<B
            if s<4 or s>10**7: print('  s~2^%d'%s.bit_length(),'c rows',live_rows(c),'B rows',live_rows(B))
