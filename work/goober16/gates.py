import sys,json,collections
from fractions import Fraction as Fr
D=json.load(open('<repo>/work/footprints/donors.json'))
def v(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e
def par(d): return d.numerator&1
def step(e,d,ub):
    al=Fr(3)**(2+e)
    if par(d)==0:
        return (e,d/2) if ub==0 else (e,(3*d+al-1)/2)
    else:
        return (e+1,(3*d-1)/2) if ub==0 else (e-1,(d+al/3)/2)
def gates():
    out={}
    for nm in ('ExtraCheap','InteriorDonors'):
        for S,C in D[nm]:
            x=v(S,2); z=v(S,3); assert S==2**x*3**z
            # combine with c = 2098 mod 2304 (2^8 * 9)
            c2=C%2**x; c3=C%3**z
            if (c2-50)%2**min(x,8) or (c3-1)%3**min(z,2): continue
            if x<8: c2=50; x=8   # comp-five forces
            if z<2: c3=1; z=2
            out[(x,c2,z,c3)]=nm
    return out
def prefix(x,c2):
    # run c = c2 mod 2^x for x steps; returns (e,delta,ou,k) with T^x(c)=(3^ou c + k)/2^x
    e,d=0,Fr(1); ou=0; k=0; u=c2
    for j in range(x):
        ub=u&1
        e,d=step(e,d,ub)
        if ub: k=3*k+2**j; ou+=1; u=(3*u+1)//2
        else: u//=2
    return e,d,ou,k
if __name__=='__main__':
    G=gates(); print('gates',len(G),collections.Counter(G.values()))
    st=collections.Counter()
    for (x,c2,z,c3),nm in G.items():
        e,d,ou,k=prefix(x,c2)
        st[(x,z,ou,e)]+=1
    for k in sorted(st,key=lambda t:(t[2]+t[1],t)): print('x',k[0],'z',k[1],'ou',k[2],'e',k[3],'n',st[k])
    # check specials: c mod 2^20 == 6010930 mod 2^20
