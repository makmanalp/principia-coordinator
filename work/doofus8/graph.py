# Decode Row314CompFiveGraph (4865 nodes) + selector (pick) from the hosted Lean. Doofus8.
import re,sys,json,glob,os
L=sys.argv[1] if len(sys.argv)>1 else '<scratch>/g20/lean/'
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def endpoint(f,j):
    c,s=f; assert s%(1<<j)==0
    m=1
    for _ in range(j):
        if c%2: m*=3
        c=T(c)
    return (c,m*(s>>j))
def upper(f): return (9*f[0]-1,9*f[1])
def inverse(k,bits,f):
    for _ in range(k):
        if bits%2==0: f=(2*f[0],2*f[1])
        else: f=((2*f[0]-1)//3,(2*f[1])//3)
        bits//=2
    return f
def load_header():
    H=[]
    files=sorted(glob.glob(L+'Row314CompFiveHeaders[0-9]*.lean'),key=lambda p:int(re.search(r'Headers(\d+)',p).group(1)))
    blocks={}
    for p in files:
        s=open(p).read()
        for m in re.finditer(r'def h(\d+) \(i : ℕ\) : Option Claim := \(#\[(.*?)\] : Array Claim\)',s,re.S):
            blocks[int(m.group(1))]=[(int(a),int(b),int(c)) for a,b,c in re.findall(r'⟨⟨(\d+),(\d+)⟩,(\d+)⟩',m.group(2))]
    for k in range(len(blocks)):
        assert len(blocks[k])==32 or k==len(blocks)-1,(k,len(blocks[k]))
        H+=blocks[k]
    return H   # (const,slope,fee)
def load_packets():
    P=[]
    files=sorted(glob.glob(L+'Row314CompFivePackets[0-9]*.lean'),key=lambda p:int(re.search(r'Packets(\d+)',p).group(1)))
    raws={}
    for p in files:
        s=open(p).read()
        for m in re.finditer(r'def raw(\d+) : List Packet := \[(.*?)\]\n\ndef chunk(\d+) : List Node := materialize header (\d+) raw',s,re.S):
            ps=[(int(a),[int(x) for x in b.split(',') if x.strip()],[int(x) for x in c.split(',') if x.strip()]) for a,b,c in re.findall(r'⟨(\d+),\[([\d,\s]*)\],\[([\d,\s]*)\]⟩',m.group(2))]
            raws[int(m.group(1))]=(int(m.group(4)),ps)
    for k in sorted(raws):
        start,ps=raws[k]
        assert start==len(P),(k,start,len(P))
        P+=ps
    return P
def decode(H,P):
    nodes=[]
    for i,(clock,deps,words) in enumerate(P):
        form=(H[i][0],H[i][1]); v=endpoint(form,clock); base=2*(len(deps)+1); es=[]
        for w in words:
            bits=w//base; tag=w%base; j=bits.bit_length()-1
            src=inverse(j,bits,v); back=(tag%2==1)
            g=((src[0]+1)//9,src[1]//9) if back else src
            prior=None if tag//2==0 else tag//2-1
            # exit
            ex=endpoint(g if back else upper(g),j)
            en=endpoint(upper(g) if back else g,j)
            assert en==v,(i,w)
            es.append((g,j,back,prior)); v=ex
        # walk must end at endpoint(upper form, some clock)?  recorded for check
        nodes.append(dict(form=form,fee=H[i][2],clock=clock,deps=deps,edges=es,end=v))
    return nodes
def load_trees():
    roots={};priors={};trees={};choices={}
    for p in sorted(glob.glob(L+'Row314CompFiveSelectorChapter*.lean')):
        s=open(p).read()
        for m in re.finditer(r'def root(\d+) : Claim := ⟨⟨(\d+), (\d+)⟩',s): roots[int(m.group(1))]=(int(m.group(2)),int(m.group(3)))
        for m in re.finditer(r'private def prior(\d+) : Array Claim := (.*)',s): priors[int(m.group(1))]=[int(x) for x in re.findall(r'root(\d+)',m.group(2))]
        for m in re.finditer(r'private def tree(\d+) : Tree := (.*)',s): trees[int(m.group(1))]=m.group(2)
    for p in sorted(glob.glob(L+'Row314CompFiveLocateChapter*.lean')):
        s=open(p).read()
        for m in re.finditer(r'private def choices(\d+) : Directory := (.*)',s): choices[int(m.group(1))]=[int(x) for x in re.findall(r'take(\d+)',m.group(2))]
    for k in priors: assert priors[k]==choices[k],k
    return roots,priors,trees
def parse_tree(s):
    toks=re.findall(r'\(|\)|\.leaf|\.prior|\.two|\.three|\d+',s); pos=[0]
    def rd():
        t=toks[pos[0]]; pos[0]+=1
        if t=='(':
            r=rd(); assert toks[pos[0]]==')'; pos[0]+=1; return r
        if t=='.leaf': x=int(toks[pos[0]]); pos[0]+=1; return ('L',x)
        if t=='.prior': x=int(toks[pos[0]]); pos[0]+=1; return ('P',x)
        if t=='.two': a=rd();b=rd(); return ('2',a,b)
        if t=='.three': a=rd();b=rd();c=rd(); return ('3',a,b,c)
        raise ValueError(t)
    return rd()
def cells(H,roots,priors,trees,k,memo={}):
    """list of (r,m,index,p0,p1): for u=r+m*v (v>=0), take_k(u)=node index at parameter p0+p1*v"""
    if k in memo: return memo[k]
    out=[]
    def par(d,n):  # offset,stride of n over d
        off=(n[0]-d[0])//d[1]; st=n[1]//d[1]
        assert d[0]+d[1]*off==n[0] and d[1]*st==n[1],(d,n)
        return off,st
    def go(t,n,r,m):   # n = current sub-claim form; u = r+m*v
        if t[0]=='L':
            d=(H[t[1]][0],H[t[1]][1]); off,st=par(d,n); out.append((r,m,t[1],off,st))
        elif t[0]=='P':
            kk=priors[k][t[1]]; d=roots[kk]; off,st=par(d,n)
            # f(off+st*v) with f=take_kk
            for (r2,m2,idx,p0,p1) in cells(H,roots,priors,trees,kk):
                # need off+st*v ≡ r2 mod m2
                from math import gcd
                g=gcd(st,m2)
                if (r2-off)%g: continue
                mm=m2//g
                v0=((r2-off)//g*pow(st//g,-1,mm))%mm if mm>1 else 0
                while off+st*v0<r2: v0+=mm
                w0=(off+st*v0-r2)//m2; w1=st*mm//m2
                out.append((r+m*v0,m*mm,idx,p0+p1*w0,p1*w1))
        elif t[0]=='2':
            for a in range(2): go(t[1+a],(n[0]+n[1]*a,n[1]*2),r+m*a,m*2)
        else:
            for a in range(3): go(t[1+a],(n[0]+n[1]*a,n[1]*3),r+m*a,m*3)
    go(parse_tree(trees[k]),roots[k],0,1)
    memo[k]=out; return out
if __name__=='__main__':
    H=load_header(); P=load_packets(); print('header',len(H),'packets',len(P))
    N=decode(H,P)
    ne=sum(len(n['edges']) for n in N); npm=sum(1 for n in N for e in n['edges'] if e[3] is None)
    bad=sum(1 for n in N for e in n['edges'] if e[3] is None and not (e[0][0]%576==82 and e[0][1]%576==0))
    print('edges',ne,'primitive',npm,'bad primitive',bad)
    roots,priors,trees=load_trees(); print('trees',len(trees))
    C=cells(H,roots,priors,trees,46); print('cells',len(C))
    from fractions import Fraction as F
    print('cover',sum(F(1,c[1]) for c in C))
    # check exactness on cells
    for (r,m,idx,p0,p1) in C:
        assert H[idx][0]+H[idx][1]*p0==2098+2304*r and H[idx][1]*p1==2304*m
    json.dump(dict(H=H,N=N,C=C),open(sys.argv[2] if len(sys.argv)>2 else 'graph.json','w'))
