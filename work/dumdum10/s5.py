import sys; sys.path.insert(0,"<scratch>/d10s")
from lib import *
balls=[tuple(b) for b in json.load(open('balls.json'))]
closure=set(open('<scratch>/d10/closure.txt').read().split())
P1=re.compile(r'⟨(\d+),\s*(\d+)⟩'); P2=re.compile(r'(\d+)\s*\+\s*(\d+)\s*\*\s*[a-zA-Z_]')
tows={'T':Tower(-206,288,balls),'S':Tower(-366,512,balls)}
tot=0
from collections import defaultdict
H=defaultdict(set)
for fn in sorted(os.listdir(A)):
    txt=open(A+fn,encoding='utf8').read()
    cands={(int(c),int(s),'form') for c,s in P1.findall(txt)}|{(int(c),int(s),'ray') for c,s in P2.findall(txt)}
    for C,S,kind in cands:
        if S<2 or S!=2**v(S,2)*3**v(S,3): continue
        if S%288 and kind=='ray': continue   # index progressions, not row-314 values
        tot+=1
        for nm,tw in tows.items():
            cl=tw.meet(C,S)
            if cl: H[(nm,fn,fn[:-5] in closure)].add((C,S,kind,tuple(cl)))
print('tested',tot)
for k in sorted(H): print(k,len(H[k]),sorted(H[k])[:4])
