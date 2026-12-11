# Build + independently replay AffineHelperChain literals. Dunce11
import json,sys,random
sys.path.insert(0,"<repo>/work/dunce11"); from loops import *
def build(nd,F,hopidx,new=None):
    """chain for caller form F on node nd using old hops hopidx (1-based), optionally new first hop (X,back)"""
    b0=N[nd]['form'][0]; M=N[nd]['form'][1]; u0=(F[0]-b0)//M; st=F[1]//M
    assert b0+M*u0==F[0] and M*st==F[1]
    hops=[]
    if new: hops.append((tuple(new[0]),new[1]))
    for k in hopidx:
        g,j,back,prior=N[nd]['edges'][k-1]; hops.append(((g[0]+g[1]*u0,g[1]*st),back))
    return dict(caller=F,start=v(F[1],2),hops=[dict(form=f,back=b,inClock=v(f[1],2),outClock=v(f[1],2)) for f,b in hops],end=v(F[1],2))
def valid(C):
    F=C['caller']; x=endpoint(F,C['start'])
    for h in C['hops']:
        f=h['form']
        if not (f[0]>0 and f[1]%(1<<h['inClock'])==0 and f[1]%(1<<h['outClock'])==0): return False
        en=endpoint(upper(f) if h['back'] else f,h['inClock'])
        if en!=x: return False
        x=endpoint(f if h['back'] else upper(f),h['outClock'])
    return x==endpoint(upper(F),C['end'])
def replay(C,n=60):
    rnd=random.Random(7); F=C['caller']
    for z in list(range(20))+[rnd.getrandbits(rnd.choice([10,70,300])) for _ in range(n)]:
        B=F[0]+F[1]*z; x=B
        for _ in range(C['start']): x=T(x)
        for h in C['hops']:
            c=h['form'][0]+h['form'][1]*z
            assert c%9==1 and c%576==82
            a,b=(9*c-1,c) if h['back'] else (c,9*c-1)
            for _ in range(h['inClock']): a=T(a)
            assert a==x,(z,h)
            for _ in range(h['outClock']): b=T(b)
            x=b
        y=9*B-1
        for _ in range(C['end']): y=T(y)
        assert x==y
    return True
def lean(C,name):
    hs=', '.join('⟨⟨%d, %d⟩, %s, %d, %d⟩'%(h['form'][0],h['form'][1],'true' if h['back'] else 'false',h['inClock'],h['outClock']) for h in C['hops'])
    return 'def %s : Chain := ⟨⟨%d, %d⟩, %d, [%s], %d⟩'%(name,C['caller'][0],C['caller'][1],C['start'],hs,C['end'])
if __name__=='__main__':
    FD=json.load(open('footdrop.json')); out=[]
    for nd in ['87','97']:
        rows=[r for r in FD[nd] if r[2]=='drop1']
        ok=0
        for f0,MF,key,pat,sh in rows:
            C=build(int(nd),(f0,MF),pat); assert valid(C) and replay(C,12); ok+=1
            out.append((int(nd),f0,MF,pat,sh))
        print('node',nd,'drop1 subclasses',len(rows),'chains valid + replayed',ok,'total share of node Foot %.4f'%sum(r[4] for r in rows))
        for f0,MF,key,pat,sh in rows[:3]:
            C=build(int(nd),(f0,MF),pat); print('  share %.3f hops %s'%(sh,pat)); print('  '+lean(C,'n%s_%d'%(nd,f0)))
    json.dump(out,open('drop_chains.json','w'))
