# Keep/Floor/Middle/Extra tests for companion-five callers + cell lookup. Doofus8
import json,random,collections
S='<scratch>/'
K=json.load(open(S+'d8keep.json')); D=json.load(open(S+'g20/data.json')); G=json.load(open(S+'d8graph.json'))
def parent(h): return 82+288*h
foot=collections.defaultdict(set)
for bk in D['Row314FootRank.CompanionBook']:
    for c,s in bk[1]: foot[s].add(c%s)
def Foot(b): return any(b%s in R for s,R in foot.items())
ji=collections.defaultdict(set)
for bk in D['Row314JointInterior.PathData']:
    for c,s in bk[1]: ji[s].add(c%s)
called=collections.defaultdict(lambda: collections.defaultdict(list))
for f,gs,name,_ in K['Row314FootCallerCheap.Paired']:
    assert f is not None
    for c,s in gs: called[s][c%s].append((c,tuple(f)))
vl=[]
for _,gs,name,ad in K['Row314VirtualLocalRays.Used']:
    assert ad is not None
    for c,s in gs: vl.append((c+s*ad[0],s*ad[1]))
direct=[tuple(x) for x in K['direct']]
def Called(b):
    for s,R in called.items():
        for c,f in R.get(b%s,()):
            if b>=c and Foot(f[0]+f[1]*((b-c)//s)): return True
    return False
def LowDonors(b):
    if any(b%s in R for s,R in ji.items()): return 'JI'
    for c,s in direct:
        if b>=c and (b-c)%s==0: return 'DS'
    for c,s in vl:
        if b>=c and (b-c)%s==0: return 'VL'
    if Called(b): return 'Called'
    return None
def classify(h):
    """h%8==7. returns (floor_reason, middle_reason)"""
    b=parent(h); fl=LowDonors(b)
    if not fl and h%288==127 and Foot(parent(226+512*((h-127)//288))): fl='legacy'
    if not fl and h%1728==1007:
        x=LowDonors(parent(4775+8192*((h-1007)//1728)))
        if x: fl='Img'+x
    md=None
    if Foot(b): md='Foot'
    elif h%1728==1007 and Foot(parent(4775+8192*((h-1007)//1728))): md='ImgFoot'
    return fl,md
cellx=collections.defaultdict(dict)
for r,m,ns_limit,ns in [(c[0],c[1],c[2],c[3]) for c in K['cells']]:
    cellx[m].setdefault(r,[]).append((ns_limit,ns))
batch=[(a,(2**p2)*(3**p3)) for a,p2,p3 in K['batch']]
def Extra(h,price):
    v=(h-7)//8
    for m,R in cellx.items():
        for lim,ns in R.get(v%m,()):
            if lim<=price: return ns
    b=parent(h)
    for a,s in batch:
        if b>=a and (b-a)%s==0: return 'batch'
    return None
def Six(h): return h%8192==4775
# selector cells
C=G['C']; cellmap=collections.defaultdict(dict)
for i,(r,m,idx,p0,p1) in enumerate(C): cellmap[m][r]=i
def cell(t):
    for m,R in cellmap.items():
        i=R.get(t%m)
        if i is not None: return i
    raise KeyError(t)
