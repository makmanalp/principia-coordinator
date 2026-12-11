# FixedClockCapShare cylinder: 3B+34=8192 t, t=2^H*u, u>=1024, t = 112019 mod 177147. Check: through clock H (and through the
# whole landed window: lower H+13, upper H+13) no arm repeats a value, arms disjoint, all values > B/K.
K=196609
def T(n): return n//2 if n%2==0 else (3*n+1)//2
bad=0;n=0
for H in range(0,41):
    v=177147
    al=next(a for a in range(1024,1024+v) if (2**H*a)%v==112019)
    for s in range(0,6):
        t=2**H*(al+v*s); assert (8192*t-34)%3==0
        B=(8192*t-34)//3
        lo=[B];up=[9*B-1]
        for i in range(H+13): lo.append(T(lo[-1]))
        for i in range(H+13): up.append(T(up[-1]))
        n+=1
        if len(set(lo))!=len(lo) or len(set(up))!=len(up) or set(lo)&set(up) or min(lo+up)*K<=B: bad+=1
print("parents",n,"bad",bad)
