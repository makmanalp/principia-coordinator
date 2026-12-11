import json,random,sys
def T(n): return n>>1 if not n&1 else (3*n+1)>>1
def it(n,k):
    for _ in range(k): n=T(n)
    return n
rnd=random.Random(7); J=json.load(open('ex_caller.json')); ent=[]; sh=0
for rho,dl,j,share,y0,ys in J['cyl'][:int(sys.argv[1])]:
    rho=int(rho); h0=7+8*rho; D=3+dl
    for _ in range(30):
        s=rnd.getrandbits(rnd.choice([3,60,400])); h=h0+(s<<D); B=82+288*h
        assert it(B,j)==it(9*B-1,j) and it(B,j-1)!=it(9*B-1,j-1)
    v0=it(82+288*h0,j); v1=it(82+288*(h0+(1<<D)),j); ent.append((h0,D,j,v0,v1-v0,share)); sh+=share
print('caller replayed',len(ent),'x30 OK; share of envelope %.5f'%sh)
open('entries_caller.txt','w').write('\n'.join('  ⟨%d, %d, %d, %d, %d, 0⟩,'%e[:5] for e in ent)+'\n')
for e in ent[:8]: print('  ⟨%d, %d, %d, %d, %d, 0⟩   share %.5f'%e)
