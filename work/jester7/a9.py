import sys; sys.path.insert(0,"<repo>/work/jester7")
from ap import *
D='<scratch>/d10/'
closure=set(open(D+'closure.txt').read().split())
P=re.compile(r'⟨\s*(\d+)\s*,\s*([0-9^* ()]+?)\s*⟩')
def ev(e):
    e=e.replace('^','**')
    if not re.fullmatch(r'[0-9* ()]+',e): return None
    try: return eval(e)
    except Exception: return None
T={'B1 caller':(66666027826,2**209*3**15),'B1 first':(7892904754,2**177*3**35),'B1 second':(51972747058,2**169*3**40),
   'Opp recv':(7892904754+14693280768*1622,14693280768*2**124),'Ball1 all':(7892904754,14693280768)}
from collections import defaultdict
H=defaultdict(lambda: defaultdict(set))
for fn in sorted(os.listdir(A)):
    if fn[:-5] not in closure: continue
    txt=open(A+fn,encoding='utf8').read()
    c=set()
    for a,b in P.findall(txt):
        S=ev(b)
        if S and S>1: c.add((int(a),S))
    for a,b in re.findall(r'(\d+)\s*\+\s*\(?([0-9^*]+)\)?\s*\*\s*[a-zA-Z_]\b',txt):
        S=ev(b)
        if S and S>1: c.add((int(a),S))
    for C2,S2 in c:
        if S2%2304: continue   # must pin the comp-five residue to be a helper/guard form
        for k,(C,S) in T.items():
            if solve(C,S,C2,S2): H[k][(C2,S2)].add(fn[:-5])
for k in T:
    print('==',k,len(H[k]))
    for (C2,S2),fs in sorted(H[k].items(),key=lambda x:x[0][1])[:14]: print('   ',C2,S2,sorted(fs)[:4],len(fs))
