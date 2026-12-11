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
    for C,S in c:
        if S%288 or C%288!=82: continue
        k=(C,S)
        if k not in seen:
            q=S
            while q%2==0:q//=2
            while q%3==0:q//=3
            seen[k]=caller_form(C,S) if q==1 else None
        r=seen[k]
        if r: 
            ft,sh,info,zm=r
            print(json.dumps([fn,incl,C,S,str(ft),str(sh),[(a,b) for a,b,_,_ in info]]))
