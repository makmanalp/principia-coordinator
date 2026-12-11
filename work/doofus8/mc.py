import sys,random,json,collections,math
sys.path.insert(0,"<repo>/work/doofus8"); from r2lib import *
rows=json.load(open(S+'d8rows.json'))
W=collections.Counter()
for r,m,idx,a,s in rows: W[(r,m)]+=576*m/s
Wc=[W[(c[0],c[1])] for c in C]
seed=int(sys.argv[1]); n=int(sys.argv[2]); rnd=random.Random(seed)
st=collections.Counter(); wt=collections.Counter(); bycell=collections.Counter()
for k in range(n):
    t=rnd.getrandbits(700); h=7+8*t
    i=cell(t); w=Wc[i]
    st['all']+=1; wt['all']+=w
    fl,md=classify(h)
    if not fl and not md: continue
    kind='Floor' if fl else 'Middle'
    st['keep_'+kind]+=1; wt['keep_'+kind]+=w
    st['why_'+str(fl)+'_'+str(md)]+=1
    if h%32768==20871: st['special']+=1; continue
    if Six(h): st['six']+=1; continue
    ex=Extra(h,1 if fl else 2**65)
    if ex: st['extra_'+ex]+=1; wt['extra']+=w; continue
    st['resid_'+kind]+=1; wt['resid_'+kind]+=w; bycell[i]+=w
print('n',n)
for k in sorted(st): print(k,st[k],'%.6f'%(st[k]/n),'W/n=%.3e'%(wt[k]/n) if k in wt else '')
print('extra W/n %.3e'%(wt['extra']/n))
tot=wt['resid_Floor']+wt['resid_Middle']
print('R2 sum-density (share of H1 parents): %.6e'%(tot/n))
top=bycell.most_common(15)
for i,w in top: print(' cell',C[i][:3],'node',C[i][2],'share %.3f'%(w/tot),'Wcell %.4f'%Wc[i])
json.dump(dict(st=st,wt=wt,bycell=bycell.most_common(400),n=n),open('mc_%d.json'%seed,'w'))
