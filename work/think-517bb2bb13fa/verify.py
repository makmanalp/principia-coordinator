# Independent replay of chain certificates with plain integers (no affine forms).
# usage: verify.py <cert.jsonl> [samples per class] [max classes, random]
import sys,json,random
G=[(456863758642,173946175488,31,0),(3469309167250,1320903770112,26,0),(749370780126514,285315214344192,29,0),(433663645906,165112971264,23,1),(1027943456338,391378894848,29,0),(1646566654546,626913312768,17,0),(93671347458610,35664401793024,26,0),(3902972810770,1486016741376,23,0),(456863758354,173946175488,31,1),(166526839923346,63403380965376,30,0),(666107359693714,253613523861504,32,1),(15611891242834,5944066965504,25,0),(20815854990418,7925422620672,27,0),(2529126381336274,962938848411648,26,0),(66685949507890,25389989167104,16,1),(74011928854834,28179280429056,32,1)]
def T(n): return n>>1 if n&1==0 else (3*n+1)>>1
def it(n,k):
    for _ in range(k): n=T(n)
    return n
def live(b):
    h,rem=divmod(b-82,288)
    if rem: return False
    if (46+162*h)%64==0 or (56+216*h)%128==0: return False
    n=3*b-278
    g=0
    while n%(4**(g+11))==0 and n>0:
        w=n//4**(g+11)
        if (3**(g+8)*w)%32==19: return False
        g+=1
    return True
def node(i,j):
    # n_i(j): entry arm of gate i (i<16) computed from the gate point itself
    if i==16:
        c,s,k,b=G[15]; p=c+s*j; return it(p if b else 9*p-1,k)
    c,s,k,b=G[i]; p=c+s*j
    return it(9*p-1 if b else p,k)
def exit_(i,j):
    c,s,k,b=G[i]; p=c+s*j
    return it(p if b else 9*p-1,k)
random.seed(7)
rows=[json.loads(l) for l in open(sys.argv[1])]
ns=int(sys.argv[2]) if len(sys.argv)>2 else 3
if len(sys.argv)>3: rows=random.sample(rows,min(len(rows),int(sys.argv[3])))
bad=0; checks=0
for row in rows:
    r,m,pa=row['r'],row['m'],row['path']
    assert pa[0]==10 and pa[-1]==11
    for _ in range(ns):
        z=random.choice([0,1,2])+random.getrandbits(random.choice([3,20,45]))
        j=r+(z<<m); C=G[10][0]+G[10][1]*j
        for t in range(1,len(pa),2):
            a,lab,b=pa[t-1],pa[t],pa[t+1]
            if lab[0]=='g':
                g=lab[1]; assert {a,b}=={g,g+1}
                p=G[g][0]+G[g][1]*j
                ok=p<C and p%576==82 and p%9==1 and live(p) and exit_(g,j)==node(g+1,j)
            else:
                ok=it(node(a,j),m)==it(node(b,j),m)
            checks+=1
            if not ok: bad+=1; print('FAIL',row,j,a,lab,b)
        assert live(C)
print('classes',len(rows),'samples each',ns,'edge checks',checks,'failures',bad)
