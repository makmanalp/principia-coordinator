# Emulates ExactGateMeetWord314 engine exactly; builds words for the row-314 centre cylinder.
def k303(r): return 122000 if (r//144)%8==5 else 81000
def k224(r): return 128000 if (r//288)%12==9 else 81000
def siteK(f):
    i,c,e=f
    if 7<=i and 3<=c:
        r=e%3456
        if r%144==91 and (3*e-1)%(2**min(i,23))!=0: return k303(r)
        if r%288==244 and (e-20)%(2**min(i,21))!=0: return k224(r)
        if r%288==82 and (r//288)%2==0: return 243000
        return 0
    return 0
def siteOK(cA,cE,f):
    K=siteK(f); i,c,e=f
    return 0<K and K*(2**i*3**c)<=cA and K*e<cE
def step(f):
    i,c,e=f
    if i<1: return None
    return (i-1,c,e//2) if e%2==0 else (i-1,c+1,(3*e+1)//2)
def exe(cA,cE,word,f):
    for m in word:
        if f is None: return None
        if m[0]=='F':
            for _ in range(m[1]):
                f=step(f)
                if f is None: return None
        elif m=='E': f=(f[0]+1,f[1],2*f[2])
        elif m=='O':
            if f[1]>=1 and f[2]%3==2: f=(f[0]+1,f[1]-1,(2*f[2]-1)//3)
            else: return None
        elif m=='N':
            s=(f[0],f[1]-2,(f[2]+1)//9)
            if f[1]>=2 and f[2]%81==8 and siteOK(cA,cE,s): f=s
            else: print('N fail',f,siteK(s)); return None
        elif m=='U':
            if f[1]>=2 and f[2]%9==1 and siteOK(cA,cE,f): f=(f[0],f[1]+2,9*f[2]-1)
            else: print('U fail',f,siteK(f)); return None
    return f
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def back(x,m):
    xs=[x]
    for _ in range(m): xs.append(T(xs[-1]))
    return ['E' if xs[j]%2==0 else 'O' for j in range(m-1,-1,-1)]
def lean(word):
    return '['+', '.join(('.F %d'%m[1]) if isinstance(m,tuple) else '.'+m for m in word)+']'
tariff=16384000
A=2**38*3**5
out={}
for s in range(3):
    z0=s+1
    C=81*2**38*z0-206; A2=81*2**34*z0-44; A1=9*2**37*z0-44; G=9*2**39*z0-53
    # backward parity words: use a large representative z to avoid accidental parity (parity fixed by forms anyway)
    w0=[('F',14)]+back(A2,10)+['U',('F',20)]+back(9*A1-1,23)+['N',('F',10)]+back(G,12)+['U',('F',36)]
    w9=[('F',35)]
    cA=tariff*A; cE=tariff*C
    g0=exe(cA,cE,w0,(38,5,C)); g9=exe(cA,cE,w9,(38,7,9*C-1))
    print(s,g0,g9,g0==g9)
    out[s]=(C,w0,w9,g0)
    # check forms numerically for some w
    for w in [0,1,5,123456789]:
        z=3*w+s+1
        CC=81*2**38*z-206
        assert CC==A*w+C
import json
json.dump({s:(v[0],lean(v[1]),lean(v[2]),v[3]) for s,v in out.items()},open('<repo>/work/lean-93244fb8eccc/words.json','w'),indent=1)
print(lean(out[0][1])); print(len(out[0][1]))
print([lean(out[s][1])==lean(out[0][1]) for s in range(3)])
