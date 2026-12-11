import sys; sys.path.insert(0,"<scratch>/d10s")
from lib import *
import random
Lj=json.load(open('lists.json'))
FOOT={k.split('|')[1]:f for k,(fn,t,f) in Lj.items() if k.startswith('Row314FootRank|') and t=='Gate'}
gates=[(C,S) for f in FOOT.values() for C,S in f]
balls=[tuple(b) for b in json.load(open('balls.json'))]
CAT={}
for line in open(A+'Row314CarrySixCatalog.lean',encoding='utf8'):
    m=re.match(r'\s*\| (\S+) : Book ⟨(\d+),(\d+)⟩ Row314FootRank\.(\S+)',line)
    if m: CAT[m.group(4)]=(int(m.group(2)),int(m.group(3)))
src=[('b729_54',16),('b6561_858',12),('b2187_674',6),('b243_203',4),('b19683_12894',7)]
txt=open(A+'Row314OwnOneFullGradeTable.lean',encoding='utf8').read()
m=re.search(r'def grades : Array Nat := #\[([\d,\s]+)\]',txt); GR=[int(x) for x in m.group(1).split(',')]; print('grades',len(GR),max(GR))
def foot(x): return [(C,S) for C,S in gates if x>=C and (x-C)%S==0]
random.seed(7); ok=0; g1=set(); g2=set()
for (name,i),(r,e) in zip(src,balls):
    C,S=FOOT[name][i]; fc,fs=CAT[name]
    for k in (43,44,47,60,101):
        for _ in range(4):
            # u odd with 2^k u = r mod 3^e
            M=3**e; u=(r*pow(2**k,-1,M))%M + M*random.randrange(1,10**6)
            if u%2==0: u+=M
            g=2**k*u; assert g%M==r and g%9==2
            c=-206+288*g; Bp=-366+512*g
            h=(c-82)//288; assert (c-82)%288==0 and (h+1)%2**k==0 and (h-127)%288==0
            t=(h-127)//288; assert Bp==82+288*(226+512*t)
            assert foot(c)==[] and foot(Bp)==[(C,S)], (foot(c),foot(Bp))
            tt=(Bp-C)//S; b=fc+fs*tt; assert b%4608==946 and foot(b)==[]
            assert 9*Bp==16*c+2
            c1=-79406+2**15*(c+206); c2=-1646+8*(c+206)
            for cc,gs in ((c1,g1),(c2,g2)):
                assert cc%576==82
                gs.add((name,GR[(((cc%419904)-82)//576)%729]))
            ok+=1
print('samples ok',ok); print('grade c1',sorted(g1)); print('grade c2',sorted(g2))
