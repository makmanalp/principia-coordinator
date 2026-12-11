import re
src=open('TwoHelperBook.lean',encoding='utf8').read()
ROWS=[]
for m in re.finditer(r'⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(true|false),(true|false),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩',src):
    g=m.groups(); ROWS.append(dict(b=int(g[0]),bs=int(g[1]),d=int(g[2]),ds=int(g[3]),e=int(g[4]),es=int(g[5]),da=g[6]=='true',ea=g[7]=='true',mD=int(g[14]),mE=int(g[15])))
assert len(ROWS)==46
def v23(n):
    a=0
    while n%2==0: n//=2;a+=1
    b=0
    while n%3==0: n//=3;b+=1
    assert n==1
    return a,b
def cls(c,s):
    # class of the progression c+s*t in row-314 terms
    if c%288!=82 or s%288: return 'row%d/%d'%(c%288, s%288)
    h=(c-82)//288; hs=s//288
    if hs%2==0 and h%2==0: return 'H1'
    if hs%8==0 and h%8==7: return 'H2'
    if hs%16==0 and h%16==3: return 'six'
    if hs%16==0: return 'h%%16=%d'%(h%16)
    return 'mixed h%%%d'%(hs%16)
if __name__=='__main__':
    for i,r in enumerate(ROWS):
        print(i,'B',cls(r['b'],r['bs']),v23(r['bs']),'D',cls(r['d'],r['ds']),v23(r['ds']),'E',cls(r['e'],r['es']),v23(r['es']),'margins',r['mD'],r['mE'])
