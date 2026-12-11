import sys; sys.path.insert(0,'<repo>/work/footprints')
from lib import *
from math import gcd
L2='<scratch>/strat/Collatz/Community/Ledger/'
def A(b): return hit(XC,b) or hit(INT,b)          # LowDonors
def X(b): return b%2304==2098 and hit(OWN,b)      # GradedDonors
def BaseS(b): return Foot(b) or A(b) or X(b)
def img127(b):
    h,r=divmod(b-82,288)
    return r==0 and h>=127 and (h-127)%288==0 and Foot(parent(226+512*((h-127)//288)))
def image(S,b):
    h,r=divmod(b-82,288)
    return r==0 and h>=1007 and (h-1007)%1728==0 and S(parent(4775+8192*((h-1007)//1728)))
def KeepS(b): return BaseS(b) or img127(b) or image(BaseS,b)
def FloorS(b): return A(b) or img127(b) or image(A,b)
def MiddleS(b): return Foot(b) or image(Foot,b)
def pexp(h):
    """log2 of the stratified price at parent h (non-Foot own-1 and Raised: lower bounds 128 / 640)."""
    b=parent(h)
    raised = b%2304==1522 or b%4608==370 or b%9216==2674 or b%9437184==6010930
    if raised: return 640
    if b%2304==2098:
        if not KeepS(b): return 632
        if FloorS(b): return 0
        if MiddleS(b): return 65
        return 94
    if b%4608==946: return 94
    if b%576==82: return 30 if Foot(b) else 128
    return 0
CELLS=[]
for fn in ('Row314StratDirect.lean','Row314StratDirectMore.lean'):
    for line in open(L2+fn,encoding='utf8'):
        m=re.match(r' \| cell\S+ \(z : ℕ\) \(grow : (\d+) ≤ .*Cells A X G \((\d+)\+(\d+)\*z\)',line)
        if m: CELLS.append((int(m.group(2)),int(m.group(3)),int(m.group(1))))
def Direct(h):
    if h%8!=7: return False
    v=(h-7)//8
    return any(v>=a and (v-a)%m==0 and (1<<pexp(h))>=fee for a,m,fee in CELLS)
def Excl2(h): return Excl(h) or Direct(h)
def F1(h): return h%2==0 and Foot(parent(h)) and not Excl2(h)
def F2(h): return h%8==7 and KeepS(parent(h)) and not Excl2(h)
def live_cheap(h): return Open(h)
