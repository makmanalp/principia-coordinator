import re,sys,hashlib
def load(path):
    src=open(path,encoding='utf-8').read()
    def book(name):
        i=src.index('def '+name+' : Codebook := [')
        j=src.index('\n\n',i)
        rows=re.findall(r'#\[([^\]]*)\]',src[i:j])
        return [[int(x) for x in r.split(',')] if r.strip() else [] for r in rows]
    sd,ss,pr,ix=[book(n) for n in('sourceDeltas','sourceStrides','parentResiduals','indexStrides')]
    i=src.index('def chunks'); j=src.index('private def digit')
    chunks=[(int(a),int(b),c) for a,b,c in re.findall(r'\((\d+),(\d+),"([^"]*)"\)',src[i:j])]
    def digit(c):
        if 'A'<=c<='Z': return ord(c)-65
        if 'a'<=c<='z': return 26+ord(c)-97
        if '0'<=c<='9': return 52+ord(c)-48
        return 62 if c=='-' else 63
    def unpack(s):
        n=0
        for c in reversed(s): n=digit(c)+64*n
        return n
    def symbol(cb,bits):
        path=0
        for row in cb:
            code=2*path+bits%2
            if code<len(row): return row[code],bits//2
            path=code-len(row); bits//=2
        return 0,bits
    rays=[(615,576,154,144),(12799,6912,136522,73728)]
    for cnt,prev,s in chunks:
        bits=unpack(s)
        for _ in range(cnt):
            delta,bits=symbol(sd,bits); st,bits=symbol(ss,bits); off,bits=symbol(pr,bits); d,bits=symbol(ix,bits)
            n=max(prev+delta,0); k=max(d*n//st+off,0)
            rays.append((n,st,10+144*k,144*d)); prev=n
    return rays
if __name__=='__main__':
    r=load(sys.argv[1]); print(len(r)); R=(4358143,2985984,34865146,23887872)
    print([i for i,x in enumerate(r) if x==R]); print(r[17311], r[0], r[1])
