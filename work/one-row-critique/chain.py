"""Critique check: one-row chain (base 224 only). Reads check.out (check_rel2.py on every cover in covers/).
Asserts DAG, own-row ratios < 1, computes exact ranks (per-row least integer; landed-uniform KS), and
compares each landed Lean residue tree's leaf classes (k0 mod M) with the cover file's."""
import re,sys
from fractions import Fraction as F
from math import floor
cov={};cur=None
for l in open('check.out'):
    if l.startswith('## '): cur={'file':l.split()[1].split('/')[-1],'buy':{},'own':F(0)}; cov[cur['file']]=cur
    elif l.startswith('OK target'):
        m=re.match(r"OK target (\d+) .*?: (\d+) progressions",l); cur['T']=m.group(1); cur['prog']=int(m.group(2)); cur['ok']=True
    else:
        m=re.match(r"\s+(\w+) \[(\d+), (\d+), (\d+)\] max (\d+)(?:/(\d+))? min",l)
        if m:
            r=F(int(m.group(5)),int(m.group(6) or 1))
            if m.group(1)=='own': cur['own']=r
            else: cur['buy'][m.group(1)]=r
CH=[('303','303_from_224.tsv',None),('314','314_from_224.303.tsv',None),('325','325_from_224.303.314.tsv',None),
    ('235','235_from_224.303.314.325.tsv',3641),('313','313_from_224.235.303.314.325_D.tsv',3073),
    ('213','213_from_224.235.303.313.314.325.tsv',2308),('214','214_from_213.224.235.303.313.314.325.tsv',24583)]
done={'224'}
for T,f,KS in CH:
    c=cov[f]; assert c.get('ok') and c['T']==T
    assert set(c['buy'])<=done,(T,set(c['buy'])-done)      # DAG: buys only rows earlier in the order
    assert c['own']<1,(T,c['own'])                         # the only loops are own-row gates, ratio < 1
    if KS: assert all(r<KS for r in c['buy'].values())
    done.add(T)
    print('%s <- %-28s own %.4f  KS(landed) %s  rho: %s'%(T,','.join(sorted(c['buy'])),float(c['own']),KS,' '.join('%s:%s'%(y,r) for y,r in sorted(c['buy'].items()))))
print('DAG ok; order 224 <',' < '.join(T for T,_,_ in CH))
def rank(mode):
    lam={'224':1}
    for T,f,KS in CH:
        c=cov[f]
        if mode=='perrow' or (mode=='landed' and not KS): lam[T]=floor(max(lam[y]*r for y,r in c['buy'].items()))+1
        else:
            K=KS or floor(max(c['buy'].values()))+1        # uniform bound c < K*B on every bought row
            lam[T]=K*max(lam[y] for y in c['buy'])
        for y,r in c['buy'].items(): assert lam[y]*r<lam[T]
    return lam
for mode,txt in (('perrow','least integer multipliers, per-row sup ratios (no file states these)'),
                 ('landed','uniform KS for the four landed files, per-row for 303/314/325'),
                 ('uniform','uniform K=floor(sup)+1 for every link (what local_step-style statements compose to)')):
    lam=rank(mode); print('\n'+mode+': '+txt)
    for T in ['224']+[t for t,_,_ in CH]: print('  lam_%s = %d'%(T,lam[T]))
    C=lam['214']; assert C==max(lam.values())
    print('  C = %d ~ %.3e ; 152C = %d ; 196609*C = %d ~ %.3e'%(C,C,152*C,196609*C,196609*C))
# ---- landed trees vs cover files
def leaves(src):
    defs={}
    for m in re.finditer(r'^def (\w+) : SevenTree :=(.*?)(?=^\S)',src,re.S|re.M):
        defs[m.group(1)]=re.findall(r'\.two|\.three|\.leaf|0x[0-9a-fA-F]+|\b\d+\b|\bc\d+\b',m.group(2))
    out=[]
    def run(name,a,m):
        toks=defs[name];pos=0
        def go(a,m):
            nonlocal pos
            t=toks[pos];pos+=1
            if t=='.leaf': pos+=2; out.append((a,m))
            elif t in defs: run(t,a,m)
            else:
                n=2 if t=='.two' else 3
                for j in range(n): go(a+m*j,m*n)
        go(a,m); assert pos==len(toks),(name,pos,len(toks))
    run('rootS',0,1); return out
if len(sys.argv)>1:
    for T,f,KS in CH:
        nm={'235':'TriplingProfile235From4','313':'TriplingProfile313No225','213':'TriplingProfile213No225','214':'TriplingProfile214Seven'}.get(T)
        if not nm: continue
        L=sorted(leaves(open(sys.argv[1]+'/'+nm+'.lean').read()))
        for g in [f]+([f.replace('_D','_N')] if '_D' in f else []):
            rows=sorted((int(x.split()[0]),int(x.split()[1])) for x in open('covers/'+g).read().split('\n')[2:] if x.strip())
            print('%s: %d Lean leaves vs %s (%d rows): leaf classes %s'%(nm,len(L),g,len(rows),'IDENTICAL' if L==rows else 'DIFFER'))
