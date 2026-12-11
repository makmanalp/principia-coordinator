import random,sys
sys.argv=['x','-4','3']
src=open('cells.py').read().split("random.seed(7)")[0]
exec(src)
random.seed(7)
helpers=[(1,0),(2,0),(2,1),(3,0),(3,1)]
m=10;D=m-2;P=3*(1<<(m-2));n=0
for _ in range(3000):
    k0=60+random.randrange(P); u0=random.randrange(1<<m)|1
    s0=sig(k0,u0,D,helpers)
    for _ in range(3):
        k1=k0+P*random.randrange(1,4); u1=u0+(random.getrandbits(80)<<m)
        s=sig(k1,u1,D,helpers)
        if s!=s0 and n<4:
            n+=1; print(k0,u0,s0,"|",k1,s)
            X,Y=arms(k0,u0);X1,Y1=arms(k1,u1); print(" X mod 2^m equal:",(X-X1)%(1<<m)==0,(Y-Y1)%(1<<m)==0, "k0+5=",k0+5)
