import sys; sys.path.insert(0,"<repo>/work/jester7")
from orc import *
D='<scratch>/d10/'
closure=set(open(D+'closure.txt').read().split())
P=re.compile(r'⟨\s*(\d+)\s*,\s*([0-9^* ()]+?)\s*⟩')
def ev(e):
    e=e.replace('^','**')
    if not re.fullmatch(r'[0-9* ()]+',e): return None
    try: return eval(e)
    except Exception: return None
def quick(C,S):
    q=S
    while q%2==0:q//=2
    while q%3==0:q//=3
    if q!=1: return None
    g=gcd(S,82944)
    if (C-36658)%g: return None
    z0,zm=solve(C,S,36658,82944)
    tC=(C+S*z0-36658)//82944; tS=S*zm//82944
    # cheap pretest: any gate?
    gs=[x for x in R if solve(tC,tS,x['r'],x['m'])]
    if not gs: return None
    F,Sh,info=classes_t(tC,tS)
    f=mu(F)/zm
    if not Sh: s='0'
    elif len(Sh)<=60: s=str(mu(Sh)/zm)
    else: s='some(%d classes)'%len(Sh)
    return str(f),s,[(a,b) for a,b,_,_ in info]
files=[(A+f,f) for f in sorted(os.listdir(A))]+[(D+'new/'+f,f) for f in sorted(os.listdir(D+'new'))]
seen={}
for path,fn in files:
    incl=fn[:-5] in closure
    txt=open(path,encoding='utf8').read()
    c=set()
    for a,b in P.findall(txt):
        S=ev(b)
        if S and S>1: c.add((int(a),S))
    for a,b in re.findall(r'(\d+)\s*\+\s*\(?([0-9^*]+)\)?\s*\*\s*[a-zA-Z_]\b',txt):
        S=ev(b)
        if S and S>1: c.add((int(a),S))
    for C,S in sorted(c):
        if S%288 or C%288!=82: continue
        k=(C,S)
        if k not in seen: seen[k]=quick(C,S)
        r=seen[k]
        if r: print(json.dumps([fn,incl,C,S,r[0],r[1],r[2]]),flush=True)
