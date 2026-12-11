import sys; sys.path.insert(0,"<scratch>/d10s")
from lib import *
Lj=json.load(open('lists.json'))
FOOT={k.split('|')[1]:f for k,(fn,t,f) in Lj.items() if k.startswith('Row314FootRank|') and t=='Gate'}
balls=[tuple(b) for b in json.load(open('balls.json'))]
closure=set(open('<scratch>/d10/closure.txt').read().split())
CAT={}; dup=0
for line in open(A+'Row314CarrySixCatalog.lean',encoding='utf8'):
    m=re.match(r'\s*\| (\S+) : Book ⟨(\d+),(\d+)⟩ Row314FootRank\.(\S+)',line)
    if m:
        if m.group(4) in CAT: dup+=1
        CAT[m.group(4)]=(int(m.group(2)),int(m.group(3)))
print('dups',dup)
src=[('b729_54',16),('b6561_858',12),('b2187_674',6),('b243_203',4),('b19683_12894',7)]
P1=re.compile(r'⟨(\d+),\s*(\d+)⟩'); P2=re.compile(r'(\d+)\s*\+\s*(\d+)\s*\*\s*[a-zA-Z_]')
tows={}
for (name,i),ball in zip(src,balls):
    C,S=FOOT[name][i]; fc,fs=CAT[name]
    tows[name]=Tower(Fr(fc)+Fr(fs)*Fr(-366-C,S),Fr(512*fs,S),[ball])
    print(name,'caller form',(fc,fs),'b0',tows[name].x0,'M',tows[name].M)
from collections import defaultdict
H=defaultdict(set); maxa=0
for fn in sorted(os.listdir(A)):
    if fn[:-5] not in closure: continue
    txt=open(A+fn,encoding='utf8').read()
    cands={(int(c),int(s),'form') for c,s in P1.findall(txt)}|{(int(c),int(s),'ray') for c,s in P2.findall(txt)}
    for C,S,kind in cands:
        if S<2 or S!=2**v(S,2)*3**v(S,3): continue
        maxa=max(maxa,v(S,2))
        if S%288: continue
        for nm,tw in tows.items():
            if tw.meet(C,S): H[(nm,C,S,kind)].add(fn)
print('max 2-exp among closure literals',maxa)
for k in sorted(H): print(k,sorted(H[k])[:6],len(H[k]))
