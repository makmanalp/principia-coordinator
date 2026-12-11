# re-check caller families against the NEWEST public bundle row314-f538d383 (TwoFamilyIndependent), text only
import sys,re,glob,json
from math import gcd
X='<scratch>/g15b/x/Collatz/Community/Ledger/'
src=open('<repo>/work/footprints/lib.py').read()
src=re.sub(r"^L=.*$","L=%r"%X,src,flags=re.M)
ns={}; exec(src,ns)
import importlib
sys.path.insert(0,'<repo>/work/footprints'); import lib as old
print('Cheap/Splice/Interior lists identical to older bundle:',ns['CHEAP']==old.CHEAP,ns['SPL']==old.SPL,ns['INTR']==old.INTR,len(ns['CHEAP']),len(ns['SPL']),len(ns['INTR']))
def gatesof(pat):
    S=set()
    for fn in sorted(glob.glob(X+pat)):
        for line in open(fn,encoding='utf8'):
            if line.startswith('def '):
                for c,s in re.findall(r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩',line): S.add((int(s),int(c)%int(s)))
    return S
FOOT=gatesof('Row314FootData*.lean'); XC=gatesof('Row314JointCheapData*.lean'); INT=gatesof('Row314InteriorBooks*.lean')
print('new bundle gates: Foot',len(FOOT),'ExtraCheap',len(XC),'Interior',len(INT))
cells=[]; rays=[]
for fn in sorted(glob.glob(X+'*.lean')):
    t=open(fn,encoding='utf8').read()
    for a,m in re.findall(r'Cells A X G \((\d+)\+(\d+)\*z\)',t): cells.append((int(a),int(m)))
    if 'TwoFamilyDirect' in fn or 'TwoFamilyLower' in fn:
        for a,m in re.findall(r'TriplingAgreementBelowWith W P \((\d+)\+(\d+)\*[a-z]\)\)',t): rays.append((int(a),int(m)))
cells=sorted(set(cells)); rays=sorted(set(rays)); print('cells (v-space)',len(cells),'direct caller rays (B-space)',len(rays))
def st(C,S,x0,mm):
    if (x0-C)%gcd(S,mm): return 0
    return 2 if mm%S==0 else 1
for B0,al,be in [tuple(map(int,a.split(','))) for a in sys.argv[1:]]:
    m=2**al*3**be; h0=(B0-82)//288; mh=m//288; v0=(h0-7)//8; mv=mh//8
    f=[(s,c,st(c,s,B0,m)) for s,c in FOOT if st(c,s,B0,m)]
    print('B0',B0,'Foot gates hit (slope,const,2=whole family):',f)
    print('   ExtraCheap hits',[(s,c) for s,c in XC if st(c,s,B0,m)],'Interior.Donors hits',[(s,c) for s,c in INT if st(c,s,B0,m)])
    print('   img127',st(127,288,h0,mh),'img1007',st(1007,1728,h0,mh),'Six',[x for x in ns['SIX'] if st(x[0],x[1],h0,mh)],
          'Cheap',[x for x in ns['CHEAP'] if st(x[0],x[1],h0,mh)],'Splice',[x for x in ns['SPL'] if st(x[0],x[1],h0,mh)],'Interior',[x for x in ns['INTR'] if st(x[0],x[1],h0,mh)])
    print('   cells hit',[x for x in cells if st(x[0],x[1],v0,mv)],'direct rays hit',[x for x in rays if st(x[0],x[1],B0,m)])
    print('   h0%8',h0%8,'h0%32768',h0%32768,'B0%2304',B0%2304,'B0%9',B0%9)
