import math
exec(open('ana.py').read().split("print('b=")[0])
def gammaincc(s,x):  # upper regularized, series/cf
    if x<=0: return 1.0
    if x<s+1:
        a=s;summ=1/s;d=summ
        for _ in range(500): a+=1; d*=x/a; summ+=d
        return 1-summ*math.exp(-x+s*math.log(x)-math.lgamma(s))
    b=x+1-s;c=1e300;d=1/b;h=d
    for i in range(1,500):
        an=-i*(i-s);b+=2;d=an*d+b;d=1/d;c=b+an/c;h*=d*c
    return math.exp(-x+s*math.log(x)-math.lgamma(s))*h
tot=0;low=[]
for B in (22,23,24):
    rows=parse(B)
    for n in range(12,B+3):
        if n not in rows: continue
        s,t,res=rows[n]
        for D in Ds:
            for lab,cnt,arr in (('s',s,res[D][0]),('t',t,res[D][1])):
                if cnt/D<200: continue
                c=sum((x-cnt/D)**2/(cnt/D) for x in arr); pv=gammaincc((D-1)/2,c/2); tot+=1
                if pv<0.01: low.append((B,n,D,lab,round(c,1),pv))
print('tests',tot,'p<0.01:',len(low)); [print(x) for x in low]
