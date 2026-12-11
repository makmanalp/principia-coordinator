# exact replay of the height-6 half theorem and the h=7 quarter family
import sys,random
sys.path.insert(0,'../think-046038e8269f'); sys.path.insert(0,'.')
from price import coef, T
def it(x,t):
    for _ in range(t): x=T(x)
    return x
random.seed(5)
tot=ok=cl=bad=0
qs=[q for q in range(1,400000,2) if q%9==2]+[random.getrandbits(random.randint(20,200))*18+11 for _ in range(20000)]
for q in qs:
    B=20+256*q; assert B%288==244 and B%9==1
    n=(3*B+4)//16; assert (3*B+4)%16==0 and it(B,4)==n and n%9==1 and n%288==244
    assert it(9*B-1,4)==27*n-7
    tot+=1
    priced = coef(n)*n<coef(B)*B
    hn=((n-20)&-(n-20)).bit_length()-3
    assert priced == (not (19<=hn<27)),(q,hn)
    g=(7+81*q)//2; assert (7+81*q)%2==0 and g*512==81*B+172
    e=(g&-g).bit_length()-1; s=g>>e
    cond=(3**e*s)%4==1
    merged = it(9*B-1,e+11)==it(9*n-1,e+7)
    if cond:
        assert merged and it(9*n-1,e+7)==(3**(e+2)*s-1)//4,(q,e)
        cl+=1
    ok+=priced
print("height 6: q tested",tot,"priced",ok,"closed by theorem",cl,"share",cl/tot)
# h=7: B=20+512q, q=5 mod 8, n=T^8(B)=1+18q in row 303
tot=0
for q in range(5,200000,8):
    B=20+512*q
    if B%9!=1: continue
    n=it(B,8); assert n==1+18*q and n%9==1 and n%144==91 and it(9*B-1,8)==27*n-8
    assert (coef(n)*n<coef(B)*B) or ((3*n-1)&-(3*n-1)).bit_length()-1>=23
    tot+=1
print("height 7 q=5 mod 8: tested",tot,"OK: n=T^8(B)=(9B+76)/256 in row 303, T^8(9B-1)=27n-8")
