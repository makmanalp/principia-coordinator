# Own code (Dingus32): affine forced-step engine, exact integers. Finds a helper chain B ~ ... ~ 9B-1 on a class of ray 29 / checks ray 40 t=13 mod 64.
import sys, collections
def v2(n):
    c=0
    while n%2==0: n//=2; c+=1
    return c
def traj(a,s,maxsteps=400):
    """forced shortcut steps on the form a+s*u while s is even; returns list of forms"""
    out=[(a,s)]
    while s%2==0 and len(out)<=maxsteps:
        if a%2==0: a//=2; s//=2
        else: a=(3*a+1)//2; s=3*s//2
        out.append((a,s))
    return out
# ray 40 check
B0,B1=27023769890578,21134460321792
print('ray40 slope 2-adic',v2(B1), B1>>v2(B1))
a,s=B0+13*B1,64*B1
X=traj(a,s); Y=traj(9*a-1,9*s)
print(len(X)-1,len(Y)-1,X[-1],Y[-1], X[-1]==Y[-1])
common=set(X)&set(Y)
print('first common', min((X.index(c),Y.index(c)) for c in common))
# ray 29
C0,C1=5004055690642,2972033482752
print('ray29 slope 2-adic',v2(C1), C1>>v2(C1))
H=[]
for line in open('<repo>/work/ray29/fixed2006.helpers.tsv'):
    if line.startswith('#'): continue
    p=line.rstrip('\n').split('\t'); H.append((int(p[1]),int(p[2]),p[3],p[4],int(p[0])))
print(len(H))
def solve(r,d):
    forms={}  # form -> list of (node, step)
    nodes={}
    def add(name,a,s):
        t=traj(a,s); nodes[name]=t
        for i,f in enumerate(t): forms.setdefault(f,[]).append((name,i))
    a,s=C0+C1*r,C1<<d
    add('B',a,s); add('9B-1',9*a-1,9*s)
    for i,(h0,h1,kind,tick,gen) in enumerate(H):
        fa,fs=h0+h1*r,h1<<d
        add(('f',i),fa,fs); add(('9f-1',i),9*fa-1,9*fs)
    adj=collections.defaultdict(list)
    for f,l in forms.items():
        if len(l)>1:
            for x in l:
                for y in l:
                    if x[0]!=y[0]: adj[x[0]].append((y[0],'ord',f,x[1],y[1]))
    for i in range(len(H)):
        adj[('f',i)].append((('9f-1',i),'ind')); adj[('9f-1',i)].append((('f',i),'ind'))
    # BFS
    prev={'B':None}; q=collections.deque(['B'])
    while q:
        x=q.popleft()
        if x=='9B-1': break
        for e in adj[x]:
            if e[0] not in prev: prev[e[0]]=(x,e); q.append(e[0])
    if '9B-1' not in prev: return None
    path=[]; x='9B-1'
    while prev[x]: path.append(prev[x]); x=prev[x][0]
    return path[::-1],nodes
if __name__=='__main__':
    for r,d in [(6278,15),(27014,15),(27526,15),(29504,15)]:
        res=solve(r,d)
        if not res: print(r,d,'no chain'); continue
        path,nodes=res
        print('class',r,d,'chain length',len(path))
        for x,e in path:
            if e[1]=='ord': print('  ',x,'--ord-->',e[0],'steps',e[3],e[4],'form',e[2])
            else: print('  ',x,'--IND-->',e[0], H[x[1]] if isinstance(x,tuple) else '')
