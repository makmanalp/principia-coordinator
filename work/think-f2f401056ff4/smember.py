"""Chart parents parent(z)=7951690+573308928z lie on the Mersenne request ray <12799,6912,136522,73728>
at t=106+7776z with source n = X-1, X=8192(91+6561z).  S-membership through that ray:
no iterate T^i(n), 0<=i<=bitlength(n), lies in (0,n)   (drops n (Nat.size n) n = false).
Tabulate by height h=v2(91+6561z) and phase of 3^(h+9)u mod 4, and how the complementary members close."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from search import classify
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def inS(n):
    x=n
    for i in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
assert (136522+73728*106)==7951690 and 73728*7776==573308928 and 12799+6912*106==8192*91-1 and 6912*7776==8192*6561
ZMAX=int(sys.argv[1]); N=40
tab={}
for z in range(ZMAX):
    w=91+6561*z; h=(w&-w).bit_length()-1; u=w>>h
    n=8192*w-1
    if not inS(n): 
        tab.setdefault(min(h,12),[0,0,0,0,0,0])[0]+=1; continue
    row=tab.setdefault(min(h,12),[0,0,0,0,0,0])
    m=3**(h+9)*u
    if m%4==3: row[1]+=1; continue
    row[2]+=1
    s=(m-1)//4
    b=classify(s%2**N,N,2)
    if b==0: row[3]+=1
    elif b is not None and b*3**(h+11)<2**(h+21): row[4]+=1   # gated at the ORIGINAL rank (gate parent < B, not tested for S)
    else: row[5]+=1
print("z <",ZMAX,"; columns: h | not in S (via this ray) | in S good phase | in S complementary | of which purchase-free (clock<=~36) | one/two gates c<B (original rank only) | open")
for h in sorted(tab): print(h if h<12 else ">=12", *tab[h])
print("total",[sum(tab[h][i] for h in tab) for i in range(6)])
