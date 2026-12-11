import re,sys,json
t=open(sys.argv[1]).read()
def book(name):
    i=t.index('def '+name+' : Codebook := ['); j=t.index('\n]',i) if '\n]' in t[i:i+10**6] else None
    seg=t[i:t.index('\n\n',i)]
    return [[int(x) for x in re.findall(r'-?\d+',a)] for a in re.findall(r'#\[([^\]]*)\]',seg)]
SD,SS,PR,IS=[book(n) for n in ['sourceDeltas','sourceStrides','parentResiduals','indexStrides']]
i=t.index('def chunks'); seg=t[i:t.index('private def digit')]
chunks=[(int(a),int(b),s) for a,b,s in re.findall(r'\((\d+),(\d+),"([^"]*)"\)',seg)]
def digit(c):
    if 'A'<=c<='Z': return ord(c)-65
    if 'a'<=c<='z': return 26+ord(c)-97
    if '0'<=c<='9': return 52+ord(c)-48
    return 62 if c=='-' else 63
def unpack(s):
    n=0
    for c in reversed(s): n=digit(c)+64*n
    return n
def symbol(bk,bits):
    path=0
    for row in bk:
        code=2*path+bits%2; bits//=2
        if code<len(row): return row[code],bits
        path=code-len(row)
    return 0,bits
rays=[(615,576,154,144),(12799,6912,136522,73728)]
for cnt,prev,s in chunks:
    bits=unpack(s)
    for _ in range(cnt):
        d,bits=symbol(SD,bits); st,bits=symbol(SS,bits); off,bits=symbol(PR,bits); dd,bits=symbol(IS,bits)
        n=max(prev+d,0); k=max(dd*n//st+off,0)
        rays.append((n,st,10+144*k,144*dd)); prev=n
print(len(rays), len(chunks)); print(rays[:6])
json.dump(rays,open(sys.argv[2],'w'))
