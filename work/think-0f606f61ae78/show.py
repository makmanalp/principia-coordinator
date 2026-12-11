from fractions import Fraction as Fr
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def show(al,be,r,R,nsteps):
    # y = al+be*s, t=r+R*s  -> y = (be/R) t + (al - be*r/R)
    for n in range(nsteps):
        p=Fr(be,R); q=Fr(al)-p*r
        print('  step',n,'value = %s*t %+s'%(p,q), '(odd)' if al%2 else '(even)', 'be even' if be%2==0 else 'BE ODD')
        if al%2==0: al//=2; be//=2
        else: al=(3*al+1)//2; be=3*be//2
show(55770,65536,23,27,13)
print()
show(10457,12288,23,27,9)
