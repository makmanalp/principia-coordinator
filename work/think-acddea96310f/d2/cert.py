import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from split import caller, solve, verify, term, T
row=sys.argv[1]; h,s,r,R,budget=map(int,sys.argv[2:7])
Ba,Bb=caller(row,h); a,b=Ba+Bb*r,Bb*2**s
p,n=solve(a,b,(row,h),R,budget,True)
print(f"caller B={a}+{b}k  X=term(B)={term(a,b)}  Y=term(9B-1)={term(9*a-1,9*b)} nodes={n}")
if p:
    verify(p,200)
    # order edges into a chain from X to Y
    X=term(a,b); cur=X; rest=list(p)
    while rest:
        e=next(e for e in rest if cur in (e[0],e[4])); rest.remove(e)
        F,c,sd,cl,G=e; nxt=G if cur==F else F
        lo=term(*c); up=term(9*c[0]-1,9*c[1])
        print(f"  Q(c), c={c[0]}+{c[1]}k class {cl} ratio {c[1]/b:.4g}: term(c)={lo} term(9c-1)={up}; joins {cur} ~ {nxt}")
        cur=nxt
    assert cur==term(9*a-1,9*b)
