# Exact checks for backlog #51 (the -2/3 tower on row 314) against the tripling rank domain.
import random
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
random.seed(51)
M=2**23*9
# B = 82+288h, B = -110 mod 2^23  <=>  h = -2/3 mod 2^18 ; h mod 8
h0=[h for h in range(2**18) if (2+3*h)%2**18==0][0]
print("tower: h = %d mod 2^18, h mod 8 = %d, h even: %s"%(h0,h0%8,h0%2==0))
bad=0; c_mod9=set(); m_rows={}
for _ in range(20000):
    h=h0+2**18*random.randrange(0,10**12)
    B=82+288*h
    assert B%9==1 and (B+110)%2**23==0
    c=it(B,2)
    if c!=(3*B+2)//4 or c!=62+216*h or it(9*c-1,21)!=it(9*B-1,23): bad+=1
    c_mod9.add(c%9)
    m=(c+1)//9   # c = 9m-1
    m_rows.setdefault(h%3,set()).add(m%9)
print("identity failures:",bad)
print("c mod 9 over the class:",sorted(c_mod9),"(rank sites need 1 mod 9)")
print("surrogate m=(c+1)/9=7+24h: m mod 9 by h mod 3:",{k:sorted(v) for k,v in m_rows.items()})
