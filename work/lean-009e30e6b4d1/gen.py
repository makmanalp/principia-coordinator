import sys
from math import gcd
def chain(a,b,k,name,var='t'):
    # affine a+b*t, k steps; b must have enough 2-power
    steps=[]
    for i in range(k):
        assert b%2==0
        if a%2==0: a2,b2=a//2,b//2; kind='even'
        else: a2,b2=(3*a+1)//2,3*b//2; kind='odd'
        steps.append((a,b,kind,a2,b2)); a,b=a2,b2
    return steps,(a,b)
def lean(name,a,b,k):
    steps,(fa,fb)=chain(a,b,k,name)
    L=[]
    for i,(x,y,kind,x2,y2) in enumerate(steps):
        L.append(f"  have h{i} : shortcutStep ({x} + {y} * t) = {x2} + {y2} * t := by\n    rw [step_{kind} (by omega)]; omega")
    body="\n".join(L)
    rw=", ".join(f"h{i}" for i in range(k))
    s=f"theorem {name} (t : ℕ) :\n    shortcutStep^[{k}] ({a} + {b} * t) = {fa} + {fb} * t := by\n{body}\n  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]\n  rw [{rw}]\n"
    return s,(fa,fb)
out=[]
s1,r1=lean("B_sixteen",126316090,113246208,16); out.append(s1)
s2,r2=lean("n_five",555099,497664,5); out.append(s2)
s3,r3=lean("nine_B_twenty",9*126316090-1,9*113246208,20); out.append(s3)
s4,r4=lean("y_one",526911,472392,1); out.append(s4)
print(r1,r2,r3,r4,file=sys.stderr)
print("\n".join(out))
