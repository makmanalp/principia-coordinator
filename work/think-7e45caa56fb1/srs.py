# Mixed binary-ternary SRS T_q for the 3x+q shortcut map (q odd, 3 !| q needed only for dynamics; q=1 is Yolcu-Aaronson-Heule's T).
# Symbols: ('L',c) left end (constant c, c odd in [1,q]); 'f','t' binary; '0','1','2' ternary; 'R' right end.
# Val_q: L_c = c ; f(x)=2x ; t(x)=2x+q ; a(x)=3x+a*q ; R = id.  D and A do not depend on q.
import sys, random
D = {('f','R'):('R',), ('t','R'):('2','R')}
A = {('f','0'):('0','f'), ('f','1'):('0','t'), ('f','2'):('1','f'),
     ('t','0'):('1','t'), ('t','1'):('2','f'), ('t','2'):('2','t')}
def canon(n,q):
    w=[]
    c=n
    while not (c%2==1 and c<=q):
        if c%2==0: w.append('f'); c//=2
        else: w.append('t'); c=(c-q)//2
    return (('L',c),)+tuple(reversed(w))+('R',)
def val(s,q):
    x=s[0][1]
    for ch in s[1:]:
        if ch=='f': x=2*x
        elif ch=='t': x=2*x+q
        elif ch=='R': pass
        else: x=3*x+int(ch)*q
    return x
def Brule(c,a,q):
    return canon(3*c+a*q,q)[:-1]
def Tq(n,q): return n//2 if n%2==0 else (3*n+q)//2
def steps(s,q):
    out=[]
    if len(s)==2 and q>1:   # end rules E_q: L_c R -> canon(T_q(c)); omitted for q=1 (YAH stop at 1)
        out.append(('D',canon(Tq(s[0][1],q),q)))
    for i in range(len(s)-1):
        p=(s[i],s[i+1])
        if p in D: out.append(('D',s[:i]+D[p]+s[i+2:]))
        elif p in A: out.append(('A',s[:i]+A[p]+s[i+2:]))
        elif isinstance(s[i],tuple) and s[i+1] in '012':
            out.append(('B',s[:i]+Brule(s[i][1],int(s[i+1]),q)+s[i+2:]))
    return out
def Tq(n,q): return n//2 if n%2==0 else (3*n+q)//2
def selftest(q,N=400,seed=1):
    rnd=random.Random(seed)
    for n in range(1,N):
        s=canon(n,q); assert val(s,q)==n
        v=n
        for _ in range(300):
            st=steps(s,q)
            if not st: break
            kind,s2=rnd.choice(st)
            if kind=='D': v=Tq(v,q)
            assert val(s2,q)==v,(n,s,s2)
            s=s2
    # B rules value check and count
    cnt=0
    for c in range(1,q+1,2):
        for a in range(3):
            r=Brule(c,a,q); assert val(r+('R',),q)==3*c+a*q; cnt+=1
    return cnt
if __name__=="__main__":
    for q in (1,5,7,1091):
        print("q",q,"B-rules",selftest(q, 300 if q<1000 else 3000),"random-derivation value check ok")
    print("B rules q=1:",[(a,Brule(1,a,1)) for a in range(3)])
    # normal forms: with q=1, 1 -> LR irreducible; with q=5 cycles show up as nonterminating
    for q,n in ((1,27),(5,19),(5,7),(1091,1)):
        s=canon(n,q); k=0; seen=set()
        while True:
            st=steps(s,q)
            if not st: print(q,n,"normal form",s,"after",k,"steps"); break
            s=st[-1][1]; k+=1
            if s in seen: print(q,n,"string cycle after",k,"steps, value",val(s,q)); break
            seen.add(s)
