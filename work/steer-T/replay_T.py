#!/usr/bin/env python3
"""Exact-integer replay: every shell comparison form in the @mali catalogue is an instance of
wtower's family T (n-d0209f2523): T_jump R(c): P(y) <-> P(9y+2), c = 4y+1 = 3^g w;
T_dyad: P(3^g w - 1) <-> P(1 + c 2^k w); T_zero: P(3^g w - 1) <-> P(w).
Plain shortcut iteration only; no floats."""
import random, sys
random.seed(20261210)
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def it(x,j):
    for _ in range(j): x=T(x)
    return x
def v2(x):
    v=0
    while x%2==0: x//=2; v+=1
    return v
def N(g,w): return 3**g*w-1
def crt_n(a, e, Vmin, res, mod3, extra_bits=40):
    """odd n with 2^a n = res (mod mod3) [mod3 a power of 3] and v2(3^e n + 1) >= Vmin (random)."""
    M2=2**Vmin
    n2=(-pow(3**e,-1,M2))%M2
    n3=(res*pow(2**a,-1,mod3))%mod3
    # CRT
    n=(n2+M2*(((n3-n2)*pow(M2,-1,mod3))%mod3))
    return n+M2*mod3*random.randrange(2**extra_bits)
cnt={}
def ok(name,cond):
    cnt.setdefault(name,[0,0]); cnt[name][0]+=1
    if not cond: cnt[name][1]+=1
def bottom(b): return b%9==1
def orbit_meet(x,y,lim=4000):
    sx={x}; 
    for _ in range(lim): x=T(x); sx.add(x)
    for _ in range(lim):
        if y in sx: return True
        y=T(y)
    return y in sx

# ---- row 314 even heights a = 2t: B = 82+288k, 46+162k = 2^a n, X = 3^(t+1) n + 1 = 2^V w
for t in range(8,31):
    a=2*t
    for Vmin in list(range(3,24))+[24]*12+[25,26,30,41,60]:
        n=crt_n(a,t+1,Vmin,46,162//2)   # 2^a n = 46 mod 81
        if n%2==0: n+=2**Vmin*81
        k,r=divmod(2**a*n-46,162); assert r==0
        B=82+288*k; X=3**(t+1)*n+1; V=v2(X); w=X>>V
        ok('314even: T^(a+6)B = 1+X/4 = 1+2^(V-2)w', it(B,a+6)==1+X//4)
        ok('314even: T^(a+5)(9B-1) = 3X/2-1', it(9*B-1,a+5)==3*X//2-1)
        ok('314even: T^(a+4+V)(9B-1) = N_V(w)', it(9*B-1,a+4+V)==N(V,w))
        if V>=24:
            m=3**(t-5)*n; H=[2**11*m+244, 2**8*3*m-44, 2**12*m-44]
            for h in H: ok('314even V>=24: helper Bottom (=1 mod 9), row 224 (=244 mod 288), 0<h<B', bottom(h) and h%288==244 and 0<h<B)
            # chain B ~ 9H1-1 ; H1 ~ H2 ; 9H2-1 ~ 9H3-1 ; H3 ~ N_(V-1)(w)   (both halves)
            ok('314even V>=24: B meets 9H1-1', orbit_meet(B,9*H[0]-1))
            ok('314even V>=24: H1 meets H2', orbit_meet(H[0],H[1]))
            ok('314even V>=24: 9H2-1 meets 9H3-1', orbit_meet(9*H[1]-1,9*H[2]-1))
            ok('314even V>=24: T^(12+V) H3 = N_(V-1)(w)', it(H[2],12+V)==N(V-1,w))
            c=3**(V-1)*w
            if c%4==1:   # near half (3^V w = 3 mod 4): one T_jump R(c)
                y=(c-1)//4
                ok('314even near: T^2 N_(V-1) = y, T^2 N_V = 9y+2', it(N(V-1,w),2)==y and it(N(V,w),2)==9*y+2)
            else:        # far half: nodes merge
                ok('314even far: T^2 N_(V-1) = T^2 N_V', it(N(V-1,w),2)==it(N(V,w),2))

# ---- row 314 odd heights a = 2t+1: X = 3^(t+2) n + 1
for t in range(3,30):
    a=2*t+1
    for Vmin in list(range(7,30))+[40]:
        n=crt_n(a,t+2,Vmin,46,81)
        if n%2==0: n+=2**Vmin*81
        k,r=divmod(2**a*n-46,162); assert r==0
        B=82+288*k; X=3**(t+2)*n+1; V=v2(X); w=X>>V
        ok('314odd: T^(a+10)B = 1+9X/2^6 = 1+9*2^(V-6)w (T_dyad c=9,k=V-6)', it(B,a+10)==1+9*X//64)
        ok('314odd: T^(a+5)(9B-1) = 9X/2-1', it(9*B-1,a+5)==9*X//2-1)
        ok('314odd: T^(a+4+V)(9B-1) = N_(V+1)(w)', it(9*B-1,a+4+V)==N(V+1,w))

# ---- row 303 (wtower table, cross-check): B = 91+144i, 272+432i = 2^a n, x = 3^h n + 1
for a in range(11,42):
    h=a//2
    for Vmin in range(2,26):
        n=crt_n(a,h,Vmin,272%27,27)     # 2^a n = 272 mod 432  <=> mod 27 (and mod 16 by a>=4)
        if n%2==0: n+=2**Vmin*27
        i,r=divmod(2**a*n-272,432); assert r==0
        B=91+144*i; x=3**h*n+1; V=v2(x); w=x>>V
        if a%2:
            ok('303odd: T^(a+V)(9B-1) = N_V(w), T^(a+V)B = w (T_zero)', it(9*B-1,a+V)==N(V,w) and it(B,a+V)==w)
        else:
            ok('303even: T^(a+V)(9B-1) = N_(V+1)(w), T^a B = 1+2^V w (T_dyad c=1,k=V)', it(9*B-1,a+V)==N(V+1,w) and it(B,a)==1+2**V*w)

# ---- pure identities
for _ in range(20000):
    y=random.randrange(1,10**30); w=2*random.randrange(10**20)+1; V=random.randrange(8,80); n_=random.randrange(0,60)
    ok('T_jump normal form: T^2(4y)=y, T^2(12y+2)=9y+2', it(4*y,2)==y and it(12*y+2,2)==9*y+2)
    # Dunderhead a=22 near half: P(z) <-> P(3^8 z + 1640), 4z+1 = 3^(V-7) w
    c=3**(V-7)*w
    if c%4==1:
        z=(c-1)//4; f=z
        for _j in range(4): f=9*f+2
        ok('a22 near: 3^8 z+1640 = f^4(z) = (3^(V+1)w-1)/4, f(y)=9y+2 (4 stacked jumps)', 3**8*z+1640==f and 4*f+1==3**(V+1)*w)
        ok('a22 near: z = T^2 N_(V-7)(w)', it(N(V-7,w),2)==z)
    # anton (K): P(t) <-> P(9t+8), t = 3^(V-1)w-1 ; residual P(2t') <-> P(2t'+1), t' = 3^V w - 1
    t_=N(V-1,w); ok('(K): 9t+8 = N_(V+1)(w)', 9*t_+8==N(V+1,w))
    t2=N(V,w); ok("(K) residual: T(2t')=N_V, T(2t'+1)=N_(V+1)", T(2*t2)==N(V,w) and T(2*t2+1)==N(V+1,w))
    # SecondaryComparisonForms.Q_of_dyadic: g = 2^n m: T^n g = m, T^n(9g-1) = 3^(n+2) m - 1  (T_zero)
    g=2**n_*w; ok('Q_of_dyadic: T^n(2^n m)=m, T^n(9*2^n m-1)=N_(n+2)(m)', it(g,n_)==w and it(9*g-1,n_)==N(n_+2,w))
    # escalator
    ok('escalator T^j(2^j u-1)=3^j u-1', it(2**n_*w-1,n_)==3**n_*w-1)
    # Theorem A identities (wtower), any odd n
    n=2*random.randrange(1,10**12)+1
    if n%6==5: ok('ThmA 5 mod 6', T((2*n-1)//3)==n)
    if n%6==1: ok('ThmA 1 mod 6', T(n)==9*((n-1)//6)+2)
    if n%6==3: ok('ThmA 3 mod 6', T(4*n+1)==9*(2*(n//3))+2 and it(4*n+1,3)==T(n))
# 3-adic location of jump instances: c = 3^g w = 4y+1  <=>  y = -1/4 mod 3^g
for g in range(1,40):
    for _ in range(50):
        w=2*random.randrange(10**9)+1
        if (3**g*w)%4==1:
            y=(3**g*w-1)//4; ok('jump at level g: 4y+1 = 0 mod 3^g', (4*y+1)%3**g==0)
bad=0
for k_,(n_,b_) in cnt.items():
    print(f'{n_:7d} checks {b_:3d} violations  {k_}'); bad+=b_
print('TOTAL violations', bad)
