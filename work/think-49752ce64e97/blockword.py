#!/usr/bin/env python3
# Class "one odd block, then any word": y+1 = 2^t u (t>=1 odd steps first), then a word A of d steps with m odd
# steps and e=d-m halvings, T^(t+d)(y)=U.  With x=T^t(y)=3^t u-1:  2^d U = 3^m x + c_A, 0<=c_A<3^m 2^e, and
# 3^t | x+1  <=>  c_A = 2^d U + 3^m (mod 3^(m+t)).  If 2^e < 3^t the residue determines c_A, hence x and y.
# Enumerate every (t,d,m) with t+d<=J, 2^(d-m)<3^t; verify candidates by exact forward iteration.
import math
K=196609
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def run(U,Y,J):
    p3=[3**i for i in range(J+2)]
    l3=math.log2(3)
    tested=0; orbit_ok=[]; paid=[]
    for d in range(0,J):
        A=U<<d
        for M in range(1,J+1):
            R=A%p3[M]
            L=R.bit_length()
            # need t=M-m>=1, t+d<=J, m<=d, 2^(d-m)<3^t, and R+3^m < 3^m 2^(d-m)
            mlo=max(0,M-(J-d)); mhi=min(d,M-1)
            for m in range(mlo,mhi+1):
                t=M-m; e=d-m
                if (1<<e)>=p3[t]: continue
                if L>m*l3+e+2 and R<p3[M]-p3[m]: continue   # no wrap and c too large
                c=R+p3[m]
                if c>=p3[M]: c-=p3[M]
                if c>=(p3[m]<<e): continue
                num=A-c
                if num<=0 or num%p3[m]: continue
                x=num//p3[m]
                if (x+1)%p3[t]: continue
                y=((x+1)//p3[t]<<t)-1
                if y<=0: continue
                tested+=1
                z=y
                for _ in range(t+d): z=T(z)
                if z==U:
                    orbit_ok.append((t,d,m,y.bit_length()))
                    if K*y<=K*Y+K-1 and y<=Y: paid.append((t,d,m))
    return orbit_ok,paid,tested
if __name__=="__main__":
    import sys,random
    if len(sys.argv)>1:   # self-test on planted ancestors
        random.seed(1)
        for t0,n0 in ((40,100),(25,30),(60,90),(12,10)):
            y=(random.getrandbits(300)|1)*2**t0-1
            z=y
            for _ in range(t0+n0): z=T(z)
            ok,paid,_=run(z,y,t0+n0+5)
            print('planted t=%d steps=%d recovered:'%(t0,t0+n0), any(b==y.bit_length() and t>=1 for t,d,m,b in ok), 'paid',paid[:3])
    else:
        U,Y=[int(l,16) for l in open('params.txt')]
        ok,paid,tested=run(U,Y,633)
        print('candidates tested',tested,'true ancestors in class',len(ok),'affordable',paid)
        print('smallest (bits of y,t,d,m):',sorted((b,t,d,m) for t,d,m,b in ok)[:8],'bits of Y',Y.bit_length())
