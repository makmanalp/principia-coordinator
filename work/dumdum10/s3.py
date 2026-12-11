import sys; sys.path.insert(0,"<scratch>/d10s")
from lib import *
Lj=json.load(open('lists.json'))
FOOT={k.split('|')[1]:f for k,(fn,t,f) in Lj.items() if k.startswith('Row314FootRank|') and t=='Gate'}
balls=[tuple(b) for b in json.load(open('balls.json'))]
# CarrySix catalog
CAT={}
for line in open(A+'Row314CarrySixCatalog.lean',encoding='utf8'):
    m=re.match(r'\s*\| (\S+) : Book ⟨(\d+),(\d+)⟩ Row314FootRank\.(\S+)',line)
    if m: CAT[m.group(4)]=(int(m.group(2)),int(m.group(3)))
print('CarrySix books',len(CAT))
src=[('b729_54',16),('b6561_858',12),('b2187_674',6),('b243_203',4),('b19683_12894',7)]
# SixImages rays, DirectImages rays
def rays(fn,name):
    out=[]
    for line in open(A+fn,encoding='utf8'):
        m=re.search(r'\| ray\d+ .*'+name+r' \((\d+)\+(\d+)\*t\)',line)
        if m: out.append((int(m.group(1)),int(m.group(2))))
    return out
SIXIM=rays('Row314TwoFamilyLower.lean','SixImages'); DIR=rays('Row314RepriceLower.lean','DirectImages')
print('SixImages',len(SIXIM),'DirectImages',len(DIR))
TICK=[(k,f) for k,(fn,t,f) in Lj.items() if k.startswith('Row314IndependentOwnOne|')]
print('IndependentOwnOne lists',len(TICK))
allgates=[(n,i,C,S) for n,f in FOOT.items() for i,(C,S) in enumerate(f)]
for (name,i),ball in zip(src,balls):
    C,S=FOOT[name][i]
    print('=====',name,'gate',i,(C,S),'ball',ball,'in CarrySix catalog:',name in CAT)
    Bp=Tower(-366,512,[ball])
    print('  DirectImages hit on B\':',[r for r in DIR if Bp.meet(*r)])
    if name not in CAT: continue
    fc,fs=CAT[name]
    x0=Fr(fc)+Fr(fs)*Fr(-366-C,S); M=Fr(512*fs,S)
    b=Tower(x0,M,[ball])
    print('  buyer anchor b0=',x0,'M=',M,'ratio b/B\'=',float(M/512), 'b0 mod 4608 2-part:', modp(x0,2,9) , 946%512)
    print('  SixImages:',[r for r in SIXIM if b.meet(*r)])
    e=[(n,j,C2,S2,b.meet(C2,S2)) for n,j,C2,S2 in allgates if b.meet(C2,S2)]
    print('  Foot gates containing buyer (candidates for Edge a b):',[(n,j,cl, n in CAT) for n,j,C2,S2,cl in e])
    t=[(k,j,b.meet(C2,S2)) for k,f in TICK for j,(C2,S2) in enumerate(f) if b.meet(C2,S2)]
    print('  IndependentOwnOne ticket gates containing buyer:',t[:10],len(t))
