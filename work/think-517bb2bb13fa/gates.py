# book b59049_36992 (Row314FootRank.b59049_36992), source B = FC + FS*j, clock 9
FC,FS,BCLK=714655666,272097792,9
G=[(456863758642,173946175488,31,0),(3469309167250,1320903770112,26,0),(749370780126514,285315214344192,29,0),(433663645906,165112971264,23,1),(1027943456338,391378894848,29,0),(1646566654546,626913312768,17,0),(93671347458610,35664401793024,26,0),(3902972810770,1486016741376,23,0),(456863758354,173946175488,31,1),(166526839923346,63403380965376,30,0),(666107359693714,253613523861504,32,1),(15611891242834,5944066965504,25,0),(20815854990418,7925422620672,27,0),(2529126381336274,962938848411648,26,0),(66685949507890,25389989167104,16,1),(74011928854834,28179280429056,32,1)]
def v2(n): return (n&-n).bit_length()-1
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def step(f):
    c,s=f
    assert s%2==0
    return (c//2,s//2) if c%2==0 else ((3*c+1)//2,3*s//2)
def endpoint(f,k):
    for _ in range(k): f=step(f)
    return f
def upper(f): return (9*f[0]-1,9*f[1])
def arms(i):
    c,s,k,b=G[i]; lo=endpoint((c,s),k); up=endpoint(upper((c,s)),k)
    return (up,lo) if b else (lo,up)   # (entry, exit)
def nodes():
    n=[endpoint((FC,FS),BCLK)]
    for i in range(16):
        e,x=arms(i); assert e==n[-1],(i,e,n[-1]); n.append(x)
    assert n[-1]==endpoint(upper((FC,FS)),BCLK)
    return n
if __name__=='__main__':
    C=G[10]
    for i,(c,s,k,b) in enumerate(G):
        h=(c-82)//288
        t=s>>v2(s); e3=0
        while t%3==0: t//=3; e3+=1
        live1=(46+162*h)%64!=0 and (56+216*h)%128!=0
        print(i,'c%%576=%d c%%4608=%d c%%2304=%d'%(c%576,c%4608,c%2304),'slope=2^%d*3^%d*%d'%(v2(s),e3,t),'clk',k,'bw',b,'c<C' if c<C[0] and s<=C[1] else 'BIG','v2(3c-278)=',v2(3*c-278),'live12',live1)
    for i,(c,s) in enumerate(nodes()):
        t=s>>v2(s); e3=0
        while t%3==0: t//=3; e3+=1
        print('node',i,c,'slope 2^%d 3^%d %d'%(v2(s),e3,t))
