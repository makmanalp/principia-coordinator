import sys; sys.path.insert(0,sys.argv[1])
from fractions import Fraction as F
import germ
def st(hit):
    if not hit: return "free"
    sure=[h for h in hit if len(h)==2]
    return ("charged %s"%(sure[0],)) if sure else "free unless in a 3^14 class (undecided)"
for (g,d,D),u0 in germ.ROWS:
    r=germ.row(g,d,D,u0,11)
    gs=sorted(r['gates'],key=lambda t:(t[2],t[1]))
    whole=[t for t in gs if t[5]]; ref=[t for t in gs if not t[5]]
    print(f"\n({g};{d},{D}) u0={u0} nodes={r['nodes']} whole-row gates<=152B: {len([t for t in whole if t[2]<=152])}; below B: {len([t for t in whole if t[2]<1])}; refined gates below B: {len([t for t in ref if t[2]<1])}")
    for k,w,rho,cN,hit,_ in [t for t in whole if t[2]<=40][:9]:
        print(f"   {k} {str(rho):>8} = {float(rho):7.3f}B  {w or 'v':<12} c0={cN:<6} {st(hit)}")
    fw=[t for t in whole if not t[4] and t[2]!=1]
    print("   cheapest free non-identity whole-row:", fw[0][0], fw[0][2], fw[0][1] if fw else None)
    if ref: print("   cheapest refined at u0:", ref[0][0], ref[0][2], float(ref[0][2]), ref[0][1])
    if (g,d,D)==(2,1,4):
        for k,w,rho,cN,hit,_ in whole:
            if w in ("IDDDD","IDDDDDDD"): print("   ANTON check", k,w,rho,cN,st(hit))
