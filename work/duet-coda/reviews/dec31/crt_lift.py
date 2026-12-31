def v2(n): return (n&-n).bit_length()-1
def odd_steps(x,k):
    out=[]
    for _ in range(k):
        y=3*x+1; e=v2(y); out.append(e); x=y>>e
    return out,x
def crt(r1,m1,r2,m2):
    return (r1+m1*((r2-r1)*pow(m1,-1,m2)%m2))%(m1*m2)
for h,l in ((7,9),(10,12),(15,20)):
    M1,M2=8192,2187
    Bm1=1980*pow(3,-l,M1)%M1; Cm1=102*pow(3,-l,M1)%M1
    Bm2=(353*pow(2,-h,M2)+1)*pow(2,-l,M2)%M2; Cm2=18*pow(2,-h-l,M2)%M2
    C=crt(Cm1,M1,Cm2,M2); B=crt(Bm1,M1,Bm2,M2)+M1*M2*10**3   # B large relative to C
    X=2**l*B-1; d=2**l*C
    assert (2**h*X-353)%729==0 and (2**h*d-18)%729==0
    a=(2**h*X-353)//729; b=(2**h*d-18)//729
    ok=True
    for j in range(3):
        e0,end0=odd_steps(1979+102*j,6)
        e1,end1=odd_steps(1979+102*j+4096*(a+b*j),6)
        cond1 = e1[:5]==e0[:5] and e1[5]==e0[5]+h and end1==X+j*d and end0==353+18*j and sum(e0)==12
        e2,end2=odd_steps(end1,l)
        cond2 = all(e==1 for e in e2) and end2==3**l*(B+j*C)-1
        e3,_=odd_steps(end2,6)
        cond3 = e3==e0
        ok &= cond1 and cond2 and cond3
        print(f'h={h} l={l} j={j}: first5 same & 6th+h & lands X+jd: {cond1}; next l exps=1 -> 3^l(B+jC)-1: {cond2}; next 6 exps = original {e0}: {cond3}')
    num=2**(12+h)*d-729*(102+4096*b); print('incoming numerator difference:',num)
