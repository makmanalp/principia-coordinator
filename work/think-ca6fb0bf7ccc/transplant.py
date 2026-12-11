import sys,re
sys.path.insert(0,'<repo>/work/think-48c702d2e2e0')
from lean_replay import *
sys.setrecursionlimit(100000)
def parse(s):
    pos=0
    def p():
        nonlocal pos
        pos+=1
        if s.startswith('.leaf',pos):
            m=re.match(r'\.leaf "([^"]*)"\)',s[pos:]); pos+=m.end(); return ('L',m.group(1))
        k=3 if s.startswith('.three',pos) else 2
        pos+= 7 if k==3 else 5
        ch=[]
        for _ in range(k):
            ch.append(p())
            if s[pos]==' ': pos+=1
        pos+=1
        return (str(k),)+tuple(ch)
    return p()
def run(e,fn,extra):
    t=parse(open(fn).read()); X=t[2][1]; out=[]
    def walk(tr,a,b,d):
        if tr[0]=='L': out.append((d,a,b,tr[1])); return
        for i in range(3): walk(tr[1+i],3*a,b+i*a,d+1)
    walk(X,4,4,0)
    old='ba'*e+'j'+'A'*(2*e); new='ba'*(e+1)+'j'+'A'*(2*e+2)
    M2=4**(e+2); rs2=[2*4**(e+1)+1]
    tot=0.0; free=0.0; kept=0.0; nleaf=0; nk=0
    for d,a,b,w in out:
        mu=3.0**-d; tot+=mu
        if 'j' not in w: free+=mu; continue
        assert w.count(old)==w.count('j'),(w,old)
        w2=w.replace(old,new); nleaf+=1; ok=0
        k=extra
        for i in range(3**k):
            if valid_leaf(M2,rs2,(a*3**k,b+i*a),w2): ok+=1
        kept+=mu*ok/3**k; nk+= ok>0
    print('e=%d -> %d: paid leaves %d, of which %d survive on some sub-ball; measure: free %.4f, paid %.4f, transplanted-valid %.4f'%(e,e+1,nleaf,nk,free,tot-free,kept))
run(1,'tree_e1.txt',3); run(2,'tree_e2.txt',3); run(3,'tree_e3b.txt',3); run(4,'tree_e4.txt',3)
