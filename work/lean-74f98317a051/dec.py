import re,sys,json
src=open(sys.argv[1]).read()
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
per=[]
for c in chunks:
    rs=readRows(c[0],c[1],unpack(c[2])); per.append(rs); rays+=rs
print(len(chunks),len(rays))
keep=lambda r: not (4*r[2]<=r[0] and 4*r[3]<=r[1])
def step(x): return x//2 if x%2==0 else (3*x+1)//2
def drops(n,f,x):
    for _ in range(f+1):
        if 0<x<n: return True
        x=step(x)
    return False
def live(r,c):
    if r[3]>0 and r[2]<=c and c%144==10:
        t=(c-r[2])//r[3]; 
        if r[2]+r[3]*t==c:
            s=r[0]+r[1]*t
            return not drops(s,s.bit_length(),s)
    return False
C=171946
rem=[i for i,r in enumerate(rays) if not keep(r)]
print(len(rem),rem)
print([ (i,rays[i]) for i,r in enumerate(rays) if live(r,C)])
cnt=[sum(1 for r in rs if not keep(r)) for rs in per]
print("cnt",cnt)
print("initial removed",[r for r in rays[:2] if not keep(r)])
# kept rays with parent match
print("kept parent match",[(i,r) for i,r in enumerate(rays) if keep(r) and r[3]>0 and r[2]<=C and (C-r[2])%r[3]==0])
print("all parent match",[(i,r) for i,r in enumerate(rays) if r[3]>0 and r[2]<=C and (C-r[2])%r[3]==0])
print("chunk79 head",per[79][0])
json.dump(cnt,open(sys.argv[2],'w'))
