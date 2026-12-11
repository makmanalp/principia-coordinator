# Goober21: equal-clock merged cylinders for the pair (x, 9x-8). Exact integers.
# class x = r + 2^n s (s>=0):  T^n x = a + 3^o1 s,  T^n(9x-8) = a2 + 3^(o2+2) s.  Merged on the whole class iff o1==o2+2 and a==a2.
import sys
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def run(r0,n0,maxn):
    out=[]  # (r,n) merged cylinders (x = r mod 2^n merges at clock n)
    # init state at depth n0
    def init(r,n):
        a=r;o1=0
        for _ in range(n):
            if a%2: o1+=1
            a=T(a)
        b=9*r-8;o2=0
        for _ in range(n):
            if b%2: o2+=1
            b=T(b)
        return a,o1,b,o2
    a,o1,b,o2=init(r0,n0)
    stack=[(r0,n0,a,o1,b,o2)]
    alive=0
    while stack:
        r,n,a,o1,b,o2=stack.pop()
        if o1==o2+2 and a==b: out.append((r,n)); continue
        if n>=maxn: alive+=1; continue
        # split s = 0/1 mod 2 : x = r + 2^n(e+2s'); T^n x = a+3^o1 e + 2*3^o1 s'
        for e in (0,1):
            a1=a+3**o1*e; b1=b+3**(o2+2)*e
            p1=o1+(a1&1); p2=o2+(b1&1)
            stack.append((r+(e<<n),n+1,T(a1),p1,T(b1),p2))
    return out,alive
if __name__=='__main__':
    r0,n0,maxn=map(int,sys.argv[1:4])
    out,alive=run(r0,n0,maxn)
    out.sort(key=lambda x:(x[1],x[0]))
    import collections
    byn=collections.Counter(n for r,n in out)
    tot=0
    for n in sorted(byn):
        tot+=byn[n]*2.0**(n0-n); print('clock',n,'cylinders',byn[n],'cum share %.5f'%tot)
    print('alive',alive,'share %.5f'%(alive*2.0**(n0-maxn)))
    for r,n in out[:40]: print(r,n)
