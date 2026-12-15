import math
from fractions import Fraction as F
# (3): d <= X <= 9/4 d on a grid of the 3-simplex
worst_lo=1e9; worst_hi=0
N=400
for i in range(N+1):
    for j in range(N+1-i):
        p=[i/N,j/N,(N-i-j)/N]
        X=3*sum((x-1/3)**2 for x in p); d=math.log(3)+sum(x*math.log(x) for x in p if x>0)
        if d>1e-12:
            worst_lo=min(worst_lo,X/d); worst_hi=max(worst_hi,X/d)
print("X/d range on grid: %.4f .. %.4f  (claim 1 <= X/d <= 2.25)"%(worst_lo,worst_hi))
# table p.6
rows=[("91/200","1/2","3/20",1253),("1/2","5/9","1/4",8303),("5/9","59/100","2/5",11064),("59/100","61/100","53/100",19034),("61/100","5/8","61/100",10484),("5/8","16/25","17/25",11968),("16/25","13/20","3/4",12283),("13/20","33/50","4/5",4753),("33/50","133/200","17/20",7948),("133/200","67/100","22/25",4379),("67/100","27/40","91/100",181)]
def mu(q): return 1/(1-q)
def Hq(q): return -math.log(1-q)-(mu(q)-1)*math.log(q)
def De(q): return mu(q)*math.log(2)-Hq(q)
ok=True
for l,r,a,marg in rows:
    l=float(F(l)); r=float(F(r)); a=float(F(a))
    c1=(1+a)*math.log(3)<mu(l)*math.log(2)
    m=4*a*a/(9*(1+a))-max(De(l),De(r))
    good=c1 and m*1e6>marg and m*1e6<marg+1.0
    ok&=good
    print("q in [%.4f,%.4f] alpha=%.3f  (1+a)log3<mu_left log2: %s  margin*1e6=%.1f (paper: exceeds %d) %s"%(l,r,a,c1,m*1e6,marg,"OK" if good else "CHECK"))
print("table all OK:",ok, " H>log3 at 91/200:",Hq(0.455)>math.log(3), " mu log2>log3:",mu(0.455)*math.log(2)>math.log(3))
print("start at t=1/10: 2 e^-0.01 [3(13/40)(91/200)^5]^(1/10) = %.4f > 1"%(2*math.exp(-0.01)*(3*(13/40)*(91/200)**5)**0.1))
print("log(39/40)=%.5f < -1/100; T+=%.4f T-=%.4f"%(math.log(39/40),math.log(27/20),math.log(100/91)))
