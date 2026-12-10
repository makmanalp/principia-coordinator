import re,sys,json
src=open(sys.argv[1]).read(); mas=open(sys.argv[2]).read()
def cb(name):
    m=re.search(r'def '+name+r' : Codebook := \[(.*?)\]\n\n',src,re.S)
    rows=re.findall(r'#\[(.*?)\]',m.group(1),re.S)
    return [[int(x) for x in r.replace('\n','').split(',') if x.strip()] for r in rows]
books=[cb(n) for n in ['sourceDeltas','sourceStrides','parentResiduals','indexStrides']]
m=re.search(r'def chunks : List \(ℕ × ℕ × String\) := \[(.*?)\]\n',src,re.S)
chunks=[(int(a),int(b),c) for a,b,c in re.findall(r'\((\d+),(\d+),"([^"]*)"\)',m.group(1))]
def digit(c):
    if 'A'<=c<='Z': return ord(c)-65
    if 'a'<=c<='z': return 26+ord(c)-97
    if '0'<=c<='9': return 52+ord(c)-48
    return 62 if c=='-' else 63
def unpack(s):
    n=0
    for c in reversed(s): n=digit(c)+64*n
    return n
def symbol(book,path,bits):
    for row in book:
        code=2*path+bits%2
        if code<len(row): return row[code],bits//2
        path=code-len(row); bits//=2
    return 0,bits
def readRows(count,prev,bits):
    out=[]
    for _ in range(count):
        delta,bits=symbol(books[0],0,bits); s,bits=symbol(books[1],0,bits)
        off,bits=symbol(books[2],0,bits); d,bits=symbol(books[3],0,bits)
        n=max(prev+delta,0); k=max(d*n//s+off,0) if s else max(off,0)
        out.append((n,s,10+144*k,144*d)); prev=n
    return out
init=[(615,576,154,144),(12799,6912,136522,73728)]
per=[readRows(c[0],c[1],unpack(c[2])) for c in chunks]
keep=lambda r: not (4*r[2]<=r[0] and 4*r[3]<=r[1])
def step(x): return x//2 if x%2==0 else (3*x+1)//2
def it(j,a):
    s=1
    for _ in range(j):
        if a%2: s*=3
        a=step(a)
    return a,s
def clockFits(r,a,b,j):
    if b%(2**j): return False
    x,s=it(j,a)
    return 0<x<r[0] and s*(b//2**j)<=r[1]
def armFits(L,r,a,b): return any(clockFits(r,a,b,j) for j in range(L+1))
def fwd(r): return r[2]>0 and armFits(30,r,r[2],r[3]) and armFits(30,r,9*r[2]-1,9*r[3])
cat=set(tuple(int(x) for x in t) for t in re.findall(r'⟨⟨(\d+), (\d+), (\d+), (\d+)⟩',mas))
print(len(cat))
allr=init+[r for rs in per for r in rs]
R1=[r for r in allr if keep(r)]; R2=[r for r in R1 if not fwd(r)]; R3=[r for r in R2 if r not in cat]
print(len(allr),len(R1),len(R2),len(R3))
c2=[];c3=[]
for rs in per:
    a=[r for r in rs if keep(r) and not fwd(r)]; c2.append(len(a)); c3.append(len([r for r in a if r not in cat]))
i2=[r for r in init if keep(r) and not fwd(r)]
print("init",len(i2),len([r for r in i2 if r not in cat]))
# valuations
import collections
v=collections.Counter()
for r in R1:
    b=r[3];k=0
    while b%2==0 and b: b//=2;k+=1
    v[k]+=1
print(sorted(v.items()))
json.dump({"c2":c2,"c3":c3,"sizes":[len(rs) for rs in per]},open('counts.json','w'))
