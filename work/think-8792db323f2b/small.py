# For every B = 10 mod 144 below 196609: do the in-band segments of B and 9B-1 (band [0,B^2]) meet?
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def seg(x,M):
    s=[];seen=set()
    while x<=M and x not in seen:
        s.append(x);seen.add(x);x=T(x)
    return s,seen
fail=[]
n=0
for B in range(10,196609,144):
    n+=1; M=B*B
    a,sa=seg(B,M); b,sb=seg(9*B-1,M)
    if not (sa&sb): fail.append((B,max(a),max(b),a[-1],b[-1]))
print(n,"candidates; no in-band meeting:",fail)
