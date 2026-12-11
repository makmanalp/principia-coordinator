# independent replay of certs.txt: pointwise Cheap7 test (as in ThreeCompanionSevenRank.Cheap7, with 795 mod 1024 standing for the two row-303 marks), T-orbits, price window
import re
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def cheap7(b):
    if b%288==244 and (56+72*(b//288))%256!=0: return True
    if b%144==91 and (3*b-1)%128!=0 and b%1024!=795: return True
    if b%288==82 and (46+162*(b//288))%64!=0 and (56+216*(b//288))%128!=0 and (3*b-278)%2**22!=0: return True
    return False
def orbit(x,n=400):
    s={x}
    for _ in range(n): x=T(x); s.add(x)
    return s
cur=None; tot=0
for line in open('certs.txt'):
    m=re.match(r'caller B=(\d+)\+(\d+)k  X=term\(B\)=\((\d+), (\d+)\)  Y=term\(9B-1\)=\((\d+), (\d+)\)',line)
    if m:
        if cur: assert chain==cur[2],"chain end"
        Ba,Bb,xa,xb,ya,yb=map(int,m.groups()); cur=(Ba,Bb,(ya,yb)); chain=(xa,xb)
        for k in range(1500):
            B=Ba+Bb*k
            assert B%144==91 and (3*B-1)%128==64 and B%9==1
            assert xa+xb*k in orbit(B) and ya+yb*k in orbit(9*B-1)
        continue
    m=re.search(r'c=(\d+)\+(\d+)k class .*joins \((\d+), (\d+)\) ~ \((\d+), (\d+)\)',line)
    if m:
        ca,cb,fa,fb,ga,gb=map(int,m.groups())
        assert (fa,fb)==chain; chain=(ga,gb)
        for k in range(1500):
            c=ca+cb*k; B=cur[0]+cur[1]*k
            assert c%9==1 and cheap7(c) and not (c%144==91 and (3*c-1)%128==64) and c<=2**34*B
            lo=orbit(c); up=orbit(9*c-1); f=fa+fb*k; g=ga+gb*k
            assert (f in lo and g in up) or (g in lo and f in up)
            tot+=1
assert chain==cur[2]
print("replay OK, helper instances:",tot)
