from fractions import Fraction as F
def odd_track(x, n):
    # returns list of (odd input, halvings elapsed before it) for odd departures s=0..n-1
    out=[]; H=0
    while len(out)<n:
        while x%2==0: x//=2; H+=1
        out.append((x,H))
        x=3*x+1
    return out
starts=(1979,2081,2183)
tr=[odd_track(x,20) for x in starts]
for s in range(16):
    xs=[t[s][0] for t in tr]; Hs=[t[s][1] for t in tr]
    print(s, xs, Hs, 'AP step' , (xs[1]-xs[0]) if xs[2]-xs[1]==xs[1]-xs[0] else None)
def S(j,b,c): return sum(F(2**tr[j][s][1]-2**tr[j-1][s][1],3**s) for s in range(b,c))
a=S(2,0,6); b=S(1,6,13)
print('first sum',a,'terms',[F(2**tr[2][s][1]-2**tr[1][s][1],3**s) for s in range(0,6)])
print('combined',a+b)
