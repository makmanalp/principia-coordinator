import re,json,random
L='<scratch>/row314b/Collatz/Community/Ledger/'
D=json.load(open('<repo>/work/footprints/donors.json'))
def idx(lst):
    d={}
    for s,c in lst: d.setdefault(s,set()).add(c)
    return d
FOOT=idx(D['Foot']); OWN=idx(D['OwnOneDonors']); XC=idx(D['ExtraCheap']); INT=idx(D['InteriorDonors'])
def hit(I,b): return any((b%s) in cs for s,cs in I.items())
def parent(h): return 82+288*h
def Foot(b): return hit(FOOT,b)
def Support(b): return (b%2304==2098 and hit(OWN,b)) or hit(XC,b) or hit(INT,b)
def Base(b): return Foot(b) or Support(b)
def Keep(b):
    if Base(b): return True
    if (b-82)%288: return False
    h=(b-82)//288
    if h>=127 and (h-127)%288==0 and Foot(parent(226+512*((h-127)//288))): return True
    if h>=1007 and (h-1007)%1728==0 and Base(parent(4775+8192*((h-1007)//1728))): return True
    return False
def prog(fn,defname):
    out=[]
    for line in open(L+fn,encoding='utf8'):
        if line.startswith('def '+defname+' '):
            out+= [(int(a),int(m)) for a,m in re.findall(r'h=(\d+)\+(\d+)\*t',line)]
            out+= [(int(r),int(m)) for m,r in re.findall(r'h%(\d+)=(\d+)',line)]
    return out
CHEAP=prog('Row314CheapOne.lean','Cheap'); SPL=prog('Row314CheapOneSplice.lean','Splice')
INTR=sum((prog('Row314JointInteriorPaid.lean',n) for n in ('Part0','Part1','Part2')),[])
SIX=[(226,512),(307,2048),(4775,8192),(6661,9216),(3921,20736),(937,73728)]
def inp(P,h): return any(h>=a and (h-a)%m==0 for a,m in P)
def Excl(h): return h%32768==20871 or inp(SIX,h) or inp(CHEAP,h) or inp(SPL,h) or any(h%m==r for r,m in INTR)
def F1(h): return h%2==0 and Foot(parent(h)) and not Excl(h)
def F2(h): return h%8==7 and Keep(parent(h)) and not Excl(h)
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def Tk(n,k):
    for _ in range(k): n=T(n)
    return n
def Open(h):
    b=parent(h)
    if (46+162*h)%64==0 or (56+216*h)%128==0: return False
    x=3*b-278; g=0
    while x%4**(g+11)==0 and x>0:
        if (3**(g+8)*(x//4**(g+11)))%32==19: return False
        g+=1
    return True
# price as a power of two exponent lower bound (exact except non-Foot own-1: >=96; Raised: >=640)
def price_exp(h):
    b=parent(h)
    raised = b%2304==1522 or b%4608==370 or b%9216==2674 or b%9437184==6010930
    if b%2304==2098 and not raised and not Keep(b): return 632
    if raised: return 640
    if b%4608==946: return 94
    if b%576==82: return 30 if Foot(b) else 96
    return 0
