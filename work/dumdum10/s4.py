import sys; sys.path.insert(0,"<scratch>/d10s")
from lib import *
Lj=json.load(open('lists.json'))
balls=[tuple(b) for b in json.load(open('balls.json'))]
closure=set(open('<scratch>/d10/closure.txt').read().split())
# inductive rays anywhere
RAYS=[]
for fn in sorted(os.listdir(A)):
    cur=None
    for line in open(A+fn,encoding='utf8'):
        m=re.match(r'^(?:private )?(?:inductive|def) (\S+)',line)
        if m: cur=m.group(1)
        if line.lstrip().startswith('|'):
            for c,s in re.findall(r'\((\d+)\+(\d+)\*[a-z]\)',line): RAYS.append((fn,cur,int(c),int(s)))
print('rays',len(RAYS))
def scan(tw,label):
    print('#####',label)
    from collections import defaultdict
    H=defaultdict(list)
    for k,(fn,t,forms) in Lj.items():
        for i,(C,S) in enumerate(forms):
            if S<=1 or S!=2**v(S,2)*3**v(S,3): continue
            cl=tw.meet(C,S)
            if cl: H[(fn,t,fn[:-5] in closure)].append((k.split('|')[1],i,C,S,cl))
    for key,vals in sorted(H.items()):
        print(' ',key,len(vals),vals[:3])
    for fn,cur,C,S in RAYS:
        if S!=2**v(S,2)*3**v(S,3) or S<=1: continue
        cl=tw.meet(C,S)
        if cl: print('  RAY',fn,cur,C,S,cl, fn[:-5] in closure)
scan(Tower(-206,288,balls),'T helpers c=-206+288g')
scan(Tower(-366,512,balls),"S' buyers B'=-366+512g")
