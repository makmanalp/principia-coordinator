# own code: find the cycle through y in T_d (n/2 or (3n+d)/2) to confirm targets are periodic
import sys
def T(n,d): return n//2 if n%2==0 else (3*n+d)//2
for d,y in [(5,19),(5,23),(5,187),(5,347),(-1,5),(-1,17),(13,131),(13,211),(7,5),(5,1),(-1,1),(13,1)]:
    z=T(y,d); c=[y]
    while z!=y and len(c)<1000: c.append(z); z=T(z,d)
    print(d,y,"periodic" if z==y else "NOT periodic", "len",len(c),"min",min(c), c[:8])
