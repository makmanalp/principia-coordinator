# Diagnostic: replay kolpakov's b=14 / b=12 suffix words on other ternary heights b, report first failure.
from math import gcd
from fractions import Fraction
m9=((36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280))
joint=m9+((288,244),(288,28))
def free(b,s): return all((b-r)%gcd(s,m)!=0 for m,r in joint)
def walk(z,word,B):
    b,s=z
    for i,mv in enumerate(word):
        if mv=='H':
            if b%2 or s%2: return ('H-parity',i)
            b//=2;s//=2
        elif mv=='D': b*=2;s*=2
        elif mv=='O':
            if b%2!=1 or s%2: return ('O-parity',i)
            b=(3*b+1)//2;s=3*s//2
        elif mv=='I':
            if b%3!=2 or s%3: return ('I-mod3',i)
            b=(2*b-1)//3;s=2*s//3
        elif mv in 'GR':
            if mv=='R':
                if (b+1)%9 or s%9: return ('R-mod9',i)
                b=(b+1)//9;s//=9
            c=(b,s)
            if b%9!=1 or s%9: return ('G-mod9',i)
            if not free(b,s): return ('gate-charged class %d mod 576'%(b%576) if s%576==0 else 'gate-mixed',i)
            if not (b<B[0] and s<=B[1]): return ('gate-unaffordable c/B=%.3f'%(s/B[1]),i)
            if mv=='G': b=9*b-1;s*=9
    return (b,s)
W14=('OODDDGOOOHHOOHHHOOOOHHIDIIDGOHHHOHHHHIDDID','OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIDDDGOOOHHOOHHH')
W12={1:('OOOOOOOOOOOOHOHOHHHOOHHIDDDDDIIIDDIDIIDIIDII','OOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIDGOHHOH'),2:('OOOOOOOO','ODGOHHOHOOHOOHOOHHHOOOHOHHHODDIIDDDIDIDIIII')}
def arms(b,res):
    m=3**b; r=(-1635*pow(2048,-1,m))%m
    k=(r+m*res,3*m)            # k = r + m*res + 3m*i, q = T/3^b has q mod 3 fixed nonzero
    q=((1635+2048*k[0])//m, 2048*3)
    if q[0]%3==0: return None
    u=(115+144*k[0],144*k[1]); B=(4*u[0],4*u[1])
    x=(2**b*q[0]-1,2**b*q[1]); y=(4*2**b*q[0]-1,4*2**b*q[1])
    return q,B,x,y
for b in range(8,17):
    for res in (0,1,2):
        A=arms(b,res)
        if A is None: continue
        q,B,x,y=A
        out=[]
        for name,(lo,hi) in (('W14',W14),('W12a',W12[1]),('W12b',W12[2])):
            a=walk(x,lo,B); c=walk(y,hi,B)
            ok = (a==c and isinstance(a[0],int))
            out.append('%s:%s'%(name,'MEET' if ok else '%s | %s'%(a if isinstance(a[0],str) else 'ok', c if isinstance(c[0],str) else 'ok')))
        print(b,'q%3=',q[0]%3,'B/N=%.2f'%(B[1]/(2**b*q[1])),'; '.join(out))
