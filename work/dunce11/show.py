import json,sys
G=json.load(open('<scratch>/d8graph.json'))
H=G['H'];N=G['N'];C=G['C']
def v(n,p):
    e=0
    while n and n%p==0: n//=p; e+=1
    return e
def fs(f): return '%d + 2^%d*3^%d*%d u'%(f[0],v(f[1],2),v(f[1],3),f[1]//(2**v(f[1],2)*3**v(f[1],3)))
for i in map(int,sys.argv[1:]):
    n=N[i]; print('NODE',i,'form',fs(n['form']),'fee',n['fee'],'log2fee',n['fee'].bit_length()-1,'clock',n['clock'],'deps',n['deps'],'end',fs(n['end']))
    for (g,j,back,prior) in n['edges']:
        print('   edge gate',fs(g),'clock',j,'back',back,'prior',prior, ('-> dep %d form %s fee %d'%(n['deps'][prior],fs(H[n['deps'][prior]][:2]),H[n['deps'][prior]][2]) if prior is not None else 'PRIMITIVE'))
    print('  cells:',[(r,m,p0,p1) for (r,m,idx,p0,p1) in C if idx==i])
