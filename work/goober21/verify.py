# Goober21: exact replay of the Merged cylinders (ex_r1.json, ex_r2.json) and the arm identities; emits SelfTwinEntry kind-0 lists.
import json,random,sys
def T(n): return n>>1 if not n&1 else (3*n+1)>>1
def it(n,k):
    for _ in range(k): n=T(n)
    return n
rnd=random.Random(5)
# identities for companion-five callers h=7+8t, B=82+288h
for _ in range(2000):
    t=rnd.getrandbits(rnd.choice([5,40,300])); h=7+8*t; B=82+288*h
    c=146+512*h; assert 9*c==16*B+2
    assert it(c,8)==it(B,4) and it(c,4)==B+1 and it(9*c-1,4)==9*B+1
    c2=8*B+2; assert it(c2,4)==(9*B+4)//2 and it(9*c2-1,4)==(81*B+20)//2 and (81*B+20)//2==9*((9*B+4)//2)-8
print('identities OK')
for fam,topn in (('r1',int(sys.argv[1])),('r2',int(sys.argv[2]))):
    J=json.load(open('ex_%s.json'%fam)); A0,AS=J['A0'],J['AS']; ent=[]; sh=0
    for rho,dl,j,share,y0,ys in J['cyl'][:topn]:
        rho=int(rho); y0=int(y0); ys=int(ys)
        if fam=='r1':   # t=6+9n  -> h_c = 98+128n ; t = rho mod 2^dl
            nu=((rho-6)*pow(9,-1,1<<dl))%(1<<dl); h0=98+128*nu; D=7+dl
        else: h0=58+64*rho; D=6+dl
        for _ in range(40):
            s=rnd.getrandbits(rnd.choice([3,60,400])); hc=h0+(s<<D); c=82+288*hc
            assert hc%2==0 and it(c,j)==it(9*c-1,j), (fam,rho,dl)
            assert all(it(c,k)!=it(9*c-1,k) for k in (j-1,)) 
            if fam=='r1': 
                assert (c-146)%512==0 and ((c-146)//512)%72==55
        # T^j value form in s for slope 288*2^D
        v0=it(82+288*h0,j); v1=it(82+288*(h0+(1<<D)),j)
        ent.append((h0,D,j,v0,v1-v0,share)); sh+=share
    print(fam,'replayed',len(ent),'cylinders x 40 members OK; share of family envelope %.5f'%sh)
    open('entries_%s.txt'%fam,'w').write('\n'.join('  ⟨%d, %d, %d, %d, %d, 0⟩,'%e[:5] for e in ent)+'\n')
    for e in ent[:12]: print('  ⟨%d, %d, %d, %d, %d, 0⟩   share %.5f'%e)
