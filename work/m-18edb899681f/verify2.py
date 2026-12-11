import sys,random,io,contextlib
sys.path.insert(0,'<repo>/work/footprints')
sys.path.insert(0,'<scratch>/zab')
import lib
with contextlib.redirect_stdout(io.StringIO()):
    import anchor as A
from germ import *
def crt(a,m,b,n): return (a + m*(((b-a)*pow(m,-1,n))%n))%(m*n)
M2=2**60
for lab,h2,blist,memb in (('-1 foot',M2-1,A.norm(A.F1),lambda h:lib.Keep(lib.parent(h))),
                          ('-1 img127',M2-1,A.norm(A.balls),lambda h:lib.Keep(lib.parent(h)) and not lib.Base(lib.parent(h))),
                          ('-2/3',two_adic(Fraction(-2,3),60),A.norm(A.F2),lambda h:lib.Foot(lib.parent(h)) and not lib.Excl(h))):
    for r,j in blist:
        ok=0
        for s in range(5):
            h=crt(h2,M2,r+random.randrange(3**5)*3**j,3**(j+5))
            ok+=memb(h)
        print(lab,(r,j),'members',ok,'/5')
