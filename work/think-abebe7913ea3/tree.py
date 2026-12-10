import sys; sys.path.insert(0,'.')
from cov import *
from fractions import Fraction as F
def lowcert(a,D,J):
    # search from the source orbit (T^16 B = T^5 n), k>=5
    n0=S0+S1*a; lim=S1*D
    for (k,c,m,o) in fwd(n0,S1*D):
        if k<5: continue
        r=back(c,m,n0,lim,J)
        if r: return (k,)+r
    return None
def run(e,dmax,J):
    stats={}
    def rec(a,D,d):
        st=stats.setdefault(d,[0,0,0,0])  # dead, cert, open(live), nodes
        st[3]+=1
        if dead(a,D) is not None:
            st[0]+=1; return
        r=lowcert(a,D,J)
        if r:
            st[1]+=1; certs.append((a,D,r)); return
        if d==dmax:
            st[2]+=1; opens.append((a,D)); return
        rec(a,2*D,d+1); rec(a+D,2*D,d+1)
    certs=[];opens=[]
    for a in range(3**e): rec(a,3**e,0)
    return stats,certs,opens
if __name__=="__main__":
    e=int(sys.argv[1]);dmax=int(sys.argv[2]);J=int(sys.argv[3])
    stats,certs,opens=run(e,dmax,J)
    tot=F(0);dd=F(0)
    for d in sorted(stats):
        dead_,c,o,nn=stats[d]
        tot+=F(c,3**e*2**d); dd+=F(dead_,3**e*2**d)
        print(d,"nodes",nn,"dead",dead_,"cert",c,"open",o,"cum cert %.5f cum dead %.5f"%(tot,dd))
    print("open measure %.6g"%(len(opens)/(3**e*2**dmax)))
    import collections
    cc=collections.Counter((r[0]-(11+v(2,D)),r[1]) for a,D,r in certs)
    print("certs by (k - forcedlen, j):",sorted(cc.items())[:60])
    for a,D,r in certs[:25]: print(a,D,"v2",v(2,D),r)
