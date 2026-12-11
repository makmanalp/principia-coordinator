import sys,json,time
GR=json.load(open('grades.json'))
def T(n): return n>>1 if n&1==0 else (3*n+1)>>1
def fwd(x,i):
    o=0
    for _ in range(i):
        if x&1: o+=1; x=(3*x+1)>>1
        else: x>>=1
    return x,o
BC,BS=472978,419904
def gate_ok(x0,i,m3):
    """x form: x0 + 2^i 3^m3 t, x0=107 mod 729, m3>=6. returns deg or None"""
    q0=(x0-107)//729
    if m3>=12: deg=GR[q0%729]
    else:
        step=(1<<i)*3**(m3-6); deg=0
        for t in range(3**(12-m3)):
            d=GR[(q0+step*t)%729]
            if d>deg:
                deg=d
                if deg>2: return None
    if deg>2: return None
    c=82+576*q0; s=(1<<(i+6))*3**(m3-4)
    sh=32*(3-deg)
    if c < (BC<<sh) and s <= (BS<<sh): return deg
    return None
def expand(a,e,I,XB):
    """yield (exit_a, exit_e, gate) ; gate=(c, slope, clocks, backwards, deg)"""
    out=[]
    stack=[(a,0,0)]
    while stack:
        x,i,o=stack.pop()
        m=e-o
        if m>=6:
            r=x%729
            if r==107:
                d=gate_ok(x,i,m)
                if d is not None:
                    ya,yo=fwd(9*x-28,i)
                    out.append((ya,m+2+yo,(82+576*((x-107)//729),(1<<(i+6))*3**(m-4),i+6,False,d)))
            if m>=8 and x%6561==935:
                x0=(x+28)//9
                d=gate_ok(x0,i,m-2)
                if d is not None:
                    ya,yo=fwd(x0,i)
                    out.append((ya,m-2+yo,(82+576*((x0-107)//729),(1<<(i+6))*3**(m-6),i+6,True,d)))
        if i<I and x<XB:
            stack.append((2*x,i+1,o))
            if x%3==2 and m>=7: stack.append(((2*x-1)//3,i+1,o+1))
    return out
if __name__=='__main__':
    I=int(sys.argv[1]); 
    X0=(598616,12); Y=(5387516,14)
    for nd in (X0,Y):
        t=time.time(); r=expand(nd[0],nd[1],I,1<<84)
        print(nd,len(r),time.time()-t)
        import collections
        print(collections.Counter(g[4] for _,_,g in r), sorted((a.bit_length(),e) for a,e,_ in r)[:40])
