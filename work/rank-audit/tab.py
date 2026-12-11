from fractions import Fraction as F
def v2(x):
    n=0
    while x%2==0: x//=2; n+=1
    return n
def row(b):
    if b%288==244: return 224
    if b%144==91: return 303
    if b%288==82: return 314
def res(b):
    if b%288==244: return 128 if (b//288)%12==9 else 81
    if b%144==91: return 122 if (b//144)%8==5 else 81
    if b%288==82:
        k=3*(b//288); return 3*(128 if k%12==9 else 81)
    return 384
d=lambda p,x: x%(2**p)==0
def m224(b): return 56+72*(b//288)
def W274(b): return 274 if (b%144==91 and (b//144)%8==5) else res(b)
def mark224(b): x=m224(b); return b%288==244 and ((d(20,x) and not d(21,x)) or (d(22,x) and not d(27,x)))
def W224(b): return 384 if mark224(b) else W274(b)
def WC(b):
    x=3*b-1
    if mark224(b) or (b%144==91 and ((d(41,x) and not d(42,x)) or (d(43,x) and not d(44,x)))): return 384
    if b%144==91 and d(8,x): return 274
    return res(b)
def W303(b): return 384 if (mark224(b) or (b%144==91 and d(8,3*b-1))) else res(b)
def W21(b): return 384 if ((b%288==244 and d(20,m224(b)) and not d(27,m224(b))) or (b%144==91 and d(8,3*b-1))) else res(b)
def W19(b): return 1024 if ((b%288==244 and d(19,m224(b)) and not d(27,m224(b))) or (b%144==91 and d(8,3*b-1))) else res(b)
def WU(b):
    if (b%288==244 and d(19,m224(b)) and not d(27,m224(b))) or (b%144==91 and d(27,3*b-1)) or (b%288==82 and d(26,46+162*(b//288))): return 131072
    x=46+162*(b//288)
    if b%288==82 and d(2,x) and not d(3,x): return 1024
    return res(b)
R={'orig':(lambda b:1,1),'res':(res,384),'W274':(W274,384),'W224':(W224,384),'WCompat':(WC,384),'W303':(W303,384),'W21':(W21,384),'W19':(W19,1024),'WU':(WU,131072)}
# class representatives: construct b for each row/height up to 50, flags
import itertools
reps={}
def add(b):
    r=row(b)
    if r==224: h=v2(m224(b)); key=(r,min(h,45),(b//288)%12==9)
    elif r==303: h=v2(3*b-1); key=(r,min(h,45),False)
    else: h=v2(46+162*(b//288)); key=(r,min(h,45),False)
    reps.setdefault(key,b)
for k in range(0,200000):
    add(244+288*k); add(91+144*k); add(82+288*k)
# high heights by CRT
for h in range(3,47):
    # 7+9k ≡ 2^(h-3) mod 2^(h-2)
    for (c,mm,r0,per,sh) in [(7,9,244,288,3),(17,27,91,144,4),(23,81,82,288,1)]:
        t=h-sh
        if t<0: continue
        M=2**(t+1)
        for extra in range(12 if r0==244 else 1):
            k=((2**t-c)*pow(mm,-1,M))%M + M*extra
            add(r0+per*k)
print(len(reps))
def mu(name,key):
    f,M=R[name]
    return F(M if key=='nb' else f(reps[key]),M)
keys=['nb']+sorted(reps)
def lvl(name):
    out={}
    for k in keys: out.setdefault(mu(name,k),[]).append(k)
    return out
def fmt(ks):
    s={}
    for k in ks:
        if k=='nb': s.setdefault('nb',[]); continue
        s.setdefault(f"{k[0]}{'*' if k[2] else ''}",[]).append(k[1])
    def rng(v):
        v=sorted(v); o=[];i=0
        while i<len(v):
            j=i
            while j+1<len(v) and v[j+1]==v[j]+1: j+=1
            o.append(str(v[i]) if i==j else f"{v[i]}-{v[j]}{'+' if v[j]==45 else ''}"); i=j+1
        return ','.join(o)
    return '; '.join(k+(':'+rng(v) if v else '') for k,v in s.items())
for n in R:
    print('==',n,'M=',R[n][1])
    for m,ks in sorted(lvl(n).items()): print('   ',m*R[n][1],'/',R[n][1],' ',fmt(ks))
print('TRANSFER: callback at A  =>  callback at B  for classes maximizing muB/muA')
import sys
for A in R:
    for B in R:
        if A==B: continue
        rat={k:mu(B,k)/mu(A,k) for k in keys}
        mx=max(rat.values())
        ks=[k for k in keys if rat[k]==mx and k!='nb']
        print(f'{A:8s}=>{B:8s} max={float(mx):9.3f}  {fmt(ks)}')
