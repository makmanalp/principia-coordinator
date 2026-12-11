# Genuine -8 family B = 2^(H+4) v - 6, 0<v<3^q, 3^q | B+8: exact sparse test on the landed lower-arm parents.
import sys
sys.argv=['x']; exec(open('parents.py').read().split("fam={}")[0])
b0c,b2c=num('b0',cr),num('b2',cr); b0t,b1t,b2t=num('b0',th),num('b1',th),num('b2',th)
print('rows',rays[15484],rays[15485])
def Bq(q,H):
    v=(-2*pow(2**(H+4),-1,3**q))%3**q
    B=2**(H+4)*v-6; assert (B+8)%3**q==0 and B%144==10
    return B,v
def show(tag,c):
    r=sparse(c); print('  ',tag,'S =',any(d is None for _,_,d in r),[(i,n.bit_length(),d) for i,n,d in r])
for q,H in [(110,440),(110,3000),(110,9000),(110,19683),(111,59049),(130,59049),(163,652),(163,19683),(163,59049),(170,59049),(200,3**10)]:
    B,v=Bq(q,H); print('q',q,'H',H,'bits B',B.bit_length())
    show('B       ',B)
    m=B//(16*3**98); p1=b1t+2**103*3**35*m; p2=b2t+2**158*m
    assert p1==2**99*(B+8)//3**63-134 and p2==2**154*(B+8)//3**98-134
    n1=2**107*(B+8)//3**70-17; n2=2**162*(B+8)//3**105-17
    assert (15484,n1) in [(i,n) for i,n,_ in sparse(p1)] and (15484,n2) in [(i,n) for i,n,_ in sparse(p2)]
    show('parent1 ',p1); show('parent2 ',p2)
    if q>=163:
        pc=b2c+2**255*(B//(16*3**159)); assert pc==2**251*(B+8)//3**159-21446
        show('crossed ',pc)
