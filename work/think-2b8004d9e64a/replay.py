# exact integer replay of the merge certificates for profile (2;2,4), v side
import random
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def Tk(n,k):
    for _ in range(k): n=T(n)
    return n
classes=[(21,582541),(21,893231),(22,58253),(22,699051),(22,1417519),(22,2097153)]
random.seed(7); ok=0
for K,w in classes:
    r=w*pow(3,-8,1<<K)%(1<<K)
    print('K=%d w=%d (w mod 4=%d)  r=3^-8*w mod 2^K=%d'%(K,w,w%4,r))
    for h in list(range(7,40))+[random.randrange(40,400) for _ in range(30)]:
        for _ in range(8):
            # m: 3^(h+1) m = w mod 2^K, 2^(h+2) m = 190 mod 243
            a=w*pow(3,-(h+1),1<<K)%(1<<K); b=190*pow(2,-(h+2),243)%243
            M=(1<<K)*243
            m0=(a*243*pow(243,-1,1<<K)+b*(1<<K)*pow(1<<K,-1,243))%M
            m=m0+M*random.randrange(0,10**random.randrange(0,30))
            assert m%2==1 and m%3!=0
            u,rem=divmod((1<<(h+2))*m-1,27); assert rem==0 and u%72==61
            B=4*u; v=(81*u-1)//4; assert v==3*(1<<h)*m-1
            X=3**(h+1)*m-1; assert Tk(v,h)==X
            N=3**(h-7)*m; assert N%(1<<K)==r
            assert Tk(3**8*N-1,K)==Tk(N-1,K), (K,w,h)
            base=(1<<(h-7))*m-1; assert Tk(base,h-7)==N-1
            assert 38*base<B and base>0
            ok+=1
print('replays ok:',ok)
# threshold for line h-6: 38(2^(h-6)m-1)<B iff 2^h m < 32704
bad=[(h,m) for h in range(1,30) for m in range(1,3000,2) if m%3 and ((1<<(h+2))*m-1)%27==0 and ((38*((1<<(h-6))*m-1)*27 < 4*((1<<(h+2))*m-1)) != ((1<<h)*m<32704)) and h>=6]
print('line h-6 threshold mismatches:',len(bad))
