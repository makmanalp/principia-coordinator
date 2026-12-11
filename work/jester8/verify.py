import pickle,random
gates=pickle.load(open('gates.pkl','rb'))
def infoot(b): return [(c,s) for c,s in gates if (b-c)%s==0]
def v(n,p):
    k=0
    while n%p==0: n//=p;k+=1
    return k
random.seed(1)
Bs=-1070
H=[(c,s) for c,s in gates if (Bs-c)%(2**v(s,2))==0]
print('gates 2-adically at -1070:',[(c%3**v(s,3),'mod 3^%d'%v(s,3),'2^%d'%v(s,2)) for c,s in sorted(H,key=lambda g:v(g[1],3))][:6])
# brute-force: random family members -> Foot?  and constructed Foot members -> helper in Foot?
n=0;f=0
for _ in range(4000):
    k=57+6*random.randrange(0,60); u=(random.getrandbits(80)<<4)|15
    B=82+288*((1<<k)*u-4); n+=1; f+=bool(infoot(B))
print('random family members in Foot:',f,'of',n)
tot=0;hf=0;cf=0
for c0,s in H:
    b=v(s,3)
    for _ in range(40):
        k=57+6*random.randrange(0,60)
        # u = 15 mod 16 and B = c0 mod 3^b
        t=((c0-Bs)//9*pow(32*2**k,-1,3**(b-2)))%3**(b-2)
        # solve u=t mod 3^(b-2), u=15 mod 16
        M=3**(b-2)
        u=t+M*((15-t)*pow(M,-1,16)%16)+16*M*random.getrandbits(60)
        assert u%16==15
        B=82+288*((1<<k)*u-4); c=(B-1070)//2
        tot+=1; hf+=bool(infoot(B)); cf+=bool(infoot(c))
print('constructed Foot callers:',hf,'of',tot,'; their helper (B-1070)/2 in Foot:',cf)
import math
cap=985396197313679713038786429090260988109145643333612735294308052108841611566674913189537905706532864
print('log2 K',math.log2(cap+1))
