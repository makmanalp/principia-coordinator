import sys
rows=[]
for line in open(sys.argv[1]).read().split('\n')[2:]:
    if not line.strip(): continue
    k0,M,wu,wv=line.split(); rows.append((int(k0),int(M),wu.strip('-'),wv.strip('-')))
def build(a,s,cells):
    if len(cells)==1 and cells[0][1]==s:
        assert cells[0][0]==a; return ('L',cells[0])
    for p in (2,3):
        if all(c[1]%(p*s)==0 for c in cells):
            kids=[]
            for i in range(p):
                sub=[c for c in cells if c[0]%(p*s)==a+i*s]
                if not sub: break
                kids.append(build(a+i*s,p*s,sub))
            else: return (p,kids)
    raise Exception(('nosplit',a,s,len(cells)))
t=build(0,1,rows)
def depth(t): return 0 if t[0]=='L' else 1+max(depth(k) for k in t[1])
print('tree ok depth',depth(t), 'maxlen', max(max(len(r[2]),len(r[3])) for r in rows))
