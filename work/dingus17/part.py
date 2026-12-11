import sys,re; sys.path.insert(0,'<repo>/work/dingus17')
from graph import *
t=rd('Row224HeightThreeComplete'); i=t.index('private def certificate'); j=t.index('\n\n',i)
toks=re.findall(r'\.leaf \d+|\.binary|\.ternary',t[i:j])
pos=0
def parse():
    global pos
    tk=toks[pos]; pos+=1
    if tk.startswith('.leaf'): return int(tk.split()[1])
    n=2 if tk=='.binary' else 3
    return tuple(parse() for _ in range(n))
TREE=parse(); assert pos==len(toks)
def select(t):
    node=TREE; q=t
    while not isinstance(node,int):
        n=len(node); node=node[q%n]; q//=n
    nd=N[node]; assert t%nd['period']==nd['seed']
    return node
