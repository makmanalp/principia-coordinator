import sys
from collections import defaultdict
TMAX=int(sys.argv[1]) if len(sys.argv)>1 else 34
# backward BFS: all c with first hitting time of 1 <= TMAX ; record t,o
info={1:(0,0)}
front=[1]
for t in range(1,TMAX+1):
    nf=[]
    for x in front:
        tt,o=info[x]
        y=2*x
        if y not in info: info[y]=(t,o); nf.append(y)
        if (2*x-1)%3==0:
            y=(2*x-1)//3
            if y%2==1 and y>1 and y not in info: info[y]=(t,o+1); nf.append(y)
    front=nf
print("centres",len(info),file=sys.stderr)
pairs=[(c,)+info[c]+info[9*c-1] for c in info if 9*c-1 in info and c>1]
print("pairs",len(pairs),file=sys.stderr)
def W(b):
    # W274 on bottom rows; None if not bottom
    if b%288==244:
        k=b//288; return (128 if k%12==9 else 81)*b
    if b%144==91:
        i=b//144; return (274 if i%8==5 else 81)*b
    if b%288==82:
        h=b//288; return (384 if h%4==3 else 243)*b
    return None
MARKS=[(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280)]
def free0(n):
    if any(n%m==r for m,r in MARKS) or n%288==28: return False
    return not (n%144 in (10,46) or n%288==118 or n%576 in (568,460))
def sources(row,a,cnt=40):
    # yield (B,n) members with exact height a (n odd)
    out=[]
    n=1
    while len(out)<cnt and n<10**6:
        v=(1<<a)*n
        if row==303 and v%432==272: out.append(((v-272)//432*144+91,n))
        if row==314 and v%162==46: out.append(((v-46)//162*288+82,n))
        if row==224 and v%72==56: out.append(((v-56)//72*288+244,n))
        n+=2
    return out
def target(row,a):
    return {303:(a-1,a+1),314:(a,a+4),224:(a-2,a+2)}[row]
BIG=27*256*64*10**9
def run(row,a,nonbottom=False):
    src=sources(row,a)
    # use large members: n -> n+BIG keeps residues mod 27*2^14
    src=[(B,n) for (B,n) in src]
    edges=defaultdict(list)
    for (c,t1,o1,t2,o2) in pairs:
        smin=max(t1,t2)-1
        for e in range(0,5):
            for s in range(max(smin,1),a+8):
                G1=s-t1+2*(e+o1); G2=s-t2+2*(e+2+o2)
                if G1==G2: continue
                ok=True
                for (B,n) in src:
                    N=n+BIG
                    v=(1<<a)*N
                    Bb={303:(v-272)//432*144+91,314:(v-46)//162*288+82,224:(v-56)//72*288+244}[row]
                    d=c+(1<<s)*3**e*N
                    if d%9!=1: ok=False;break
                    wd=W(d)
                    if wd is None:
                        if not nonbottom or not free0(d): ok=False;break
                        wd=384*d
                    if wd>=W(Bb): ok=False;break
                if ok: edges[(min(G1,G2),max(G1,G2))].append((c,s,e,t1,o1,t2,o2))
    # connectivity
    g0,g1=target(row,a)
    adj=defaultdict(set)
    for (x,y) in edges: adj[x].add(y); adj[y].add(x)
    seen={g0}; st=[g0]; par={}
    while st:
        x=st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); par[y]=x; st.append(y)
    path=None
    if g1 in seen:
        path=[g1]
        while path[-1]!=g0: path.append(par[path[-1]])
    return edges,path
for row in (224,303,314):
    for a in range(4,48):
        if row==224 and a<19: continue
        if not sources(row,a): continue
        e0,p0=run(row,a)
        e1,p1=run(row,a,True)
        new=sorted(k for k in e1 if k not in e0 and abs(k[0]-a)<=6)
        desc=''
        if p1:
            desc=' | '.join(f"{min(x,y)}-{max(x,y)}:c={e1[(min(x,y),max(x,y))][0][:3]}" for x,y in zip(p1,p1[1:]))
        print(row,a,'bottom-only:','COV' if p0 else 'open','with nonbottom:','COV' if p1 else 'open','new edges:',new[:8],desc)
