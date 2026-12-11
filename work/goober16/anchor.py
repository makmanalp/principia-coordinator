# integer anchors: all return words (ungated) through h=a exactly: c integer, T^n(c)=y=71+243a, T^n(9c-1)=9y-16, equal odd counts, n<=N
import sys
sys.path.insert(0,'<repo>/work/footprints')
from lib import *
N=int(sys.argv[1])
for a in (-1,-17,-9,-4):
    y=71+243*a; z=9*y-16
    assert Tk(parent(a),5)==y and Tk(9*parent(a)-1,5)==z
    st=[(y,0,0)]; nodes=0; hits=[]
    while st:
        x,n,o=st.pop(); nodes+=1
        if n:
            d=9*x-1; q=0
            for _ in range(n): q+=d&1; d=T(d)
            if d==z and q==o: hits.append((x,n,o))
        if n<N:
            st.append((2*x,n+1,o))
            if (2*x-1)%3==0: st.append(((2*x-1)//3,n+1,o+1))
    c5=[t for t in hits if t[0]%2304==2098]
    low=[t for t in c5 if hit(XC,t[0]) or hit(INT,t[0])]
    print('anchor h=%d y=%d: preimages searched %d (n<=%d); ungated return words %d; comp-five %d; in LowDonors %d'%(a,y,nodes,N,len(hits),len(c5),len(low)),flush=True)
    for t in sorted(hits,key=lambda t:t[1])[:6]: print('    c=%d n=%d O=%d ratio c/B=%.3f tier:%s'%(t[0],t[1],t[2],t[0]/parent(a),'c5' if t[0]%2304==2098 else '-'))
    for t in low[:5]: print('    LOW c=%d n=%d O=%d'%t)
