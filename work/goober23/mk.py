import sys,re
exec(open('verify.py').read().split("if __name__")[0])
def odd(c,j):
    o=0
    for _ in range(j): o+=c%2; c=T(c)
    return o
def v3(n):
    k=0
    while n%3==0: n//=3;k+=1
    return k
def build(log,caller,clock,d,p):
    L=open(log).read().split('FOUND\n')[1].strip().split('\n')
    k=L.index('--'); s1=L[:k]; s0=L[k+1:]
    if (s1 and s1[0].startswith('G side=0')) or (s0 and s0[0].startswith('G side=1')): s1,s0=s0,s1
    rec=[]
    def P(l):
        m=re.match(r'G side=(\d) x0=(\d+) i=(\d+) bw=(\d) deg=(\d+) from=(\d+),(\d+) to=(\d+),(\d+)',l)
        return dict(x0=int(m[2]),i=int(m[3]),bw=int(m[4]),deg=int(m[5]),fr=(int(m[6]),int(m[7])),to=(int(m[8]),int(m[9])))
    seq=[P(l) for l in s0[::-1]]+[dict(P(l),bw=1-P(l)['bw'],fr=P(l)['to'],to=P(l)['fr']) for l in s1]
    rs=[]
    for g in seq:
        six=g['deg']==0
        if six: c0=946+4608*((g['x0']-50)//243); j=g['i']+9; assert (g['x0']-50)%243==0
        else: c0=82+576*((g['x0']-107)//729); j=g['i']+6; assert (g['x0']-107)%729==0
        e=g['fr'][1]
        k3=e-2-odd(9*c0-1,j) if g['bw'] else e-odd(c0,j)
        s=2**j*3**k3
        per=1
        if not six:
            per=419904//gcd(s,419904)
        r=((c0,s),j,bool(g['bw']),g['deg'],per)
        assert entry(r)==(g['fr'][0],3**g['fr'][1]),(entry(r),g)
        assert exit_(r)==(g['to'][0],3**g['to'][1])
        rs.append(r)
    ok=book(caller,clock,d,p,rs)
    return rs,ok
if __name__=='__main__':
    caller=(int(sys.argv[2]),int(sys.argv[3])); d=int(sys.argv[4]); p=int(sys.argv[5])
    rs,ok=build(sys.argv[1],caller,6,d,p)
    print('Book replay:',ok,'tickets',len(rs))
    import math
    for (c,s),j,bw,dg,per in rs:
        h=(c-82)//288
        print(' ', 'six' if h%16==3 else ('own1' if h%2==0 else ('five' if h%8==7 else '?')),'c=%d slope=2^%d*3^%d clocks=%d %s deg=%d per=%d  (c/B=2^%.1f)'%(c,(s&-s).bit_length()-1,v3(s),j,'B' if bw else 'F',dg,per,math.log2(c/caller[0])))
    print(lean(rs))
