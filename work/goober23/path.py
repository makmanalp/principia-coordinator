import re,sys
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def endpoint(c,s,j):
    assert s%(2**j)==0
    o=0;x=c
    for _ in range(j):
        if x%2: o+=1
        x=T(x)
    return (x,3**o*(s>>j))
def v3(n):
    k=0
    while n%3==0: n//=3;k+=1
    return k
def show(caller,clock,tix):
    c,s=caller
    X=endpoint(c,s,clock); Y=endpoint(9*c-1,9*s,clock)
    print('start',X[0],'3^%d'%v3(X[1]),'target',Y[0],'3^%d'%v3(Y[1]))
    for (gc,gs,j,bw,deg,per) in tix:
        lo=endpoint(gc,gs,j); hi=endpoint(9*gc-1,9*gs,j)
        en,ex=(hi,lo) if bw else (lo,hi)
        h=(gc-82)//288
        typ='own1' if h%2==0 else ('five' if h%8==7 else ('six' if h%16==3 else '?'))
        import math
        print(f"{'B' if bw else 'F'} j={j} c={gc} (2^{math.log2(gc):.1f}) slope=2^{(gs&-gs).bit_length()-1}*3^{v3(gs)} {typ} deg={deg} per={per} entry={en[0]},3^{v3(en[1])} ok={en==X} exit={ex[0]},3^{v3(ex[1])}")
        X=ex
    print('end ok',X==Y)
if __name__=='__main__':
    line=sys.stdin.read()
    tix=[(int(a),int(b),int(j),bw=='true',int(d),int(p)) for a,b,j,bw,d,p in re.findall(r'⟨⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩,(\d+),(\d+)⟩',line)]
    show((int(sys.argv[1]),int(sys.argv[2])),int(sys.argv[3]),tix)
