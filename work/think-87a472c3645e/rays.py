import re,sys,json
from fractions import Fraction as Fr
from collections import Counter
src=open('/private/tmp/claude-501/s/990722999094/scratchpad/TriplingMersenneSupport.lean').read()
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
rays=[(615,576,154,144),(12799,6912,136522,73728)]
for c in chunks: rays+=readRows(c[0],c[1],unpack(c[2]))
json.dump(rays,open('rays.json','w'))
print(len(rays), len(set(rays)))
# affine relation parent = a*source + b
rat=Counter()
zero=0
for (sb,ss,pb,ps) in rays:
    if ss==0 or ps==0: zero+=1; continue
    a=Fr(ps,ss); b=Fr(pb)-a*sb
    rat[(a,b)]+=1
print("zero stride",zero,"distinct (a,b)",len(rat))
A=Counter()
for (a,b),n in rat.items(): A[a]+=n
for a,n in sorted(A.items()): print(a, float(a), n)
print("min parentBase", sorted(set(r[2] for r in rays))[:5])
print("rays with a<=1/4:", sum(n for a,n in A.items() if a<=Fr(1,4)), " a<2:",sum(n for a,n in A.items() if a<2))
