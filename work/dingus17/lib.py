import re,os
D='<scratch>/d17/lean/'
def rd(n): return open(D+n+'.lean').read()
GATE=re.compile(r'⟨⟨(\d+),\s*(\d+)⟩,\s*(\d+),\s*(true|false)⟩')
def gates(s): return [(int(a),int(b),int(c),d=='true') for a,b,c,d in GATE.findall(s)]
# (II) menu leaves: ⟨base,step,seed,period,clocks,[gates]⟩
MLEAF=re.compile(r'Leaf := ⟨(\d+),(\d+),(\d+),(\d+),(\d+),\[(.*?)\]⟩\s*$',re.M)
def menu_leaves(fname):
    out=[]; t=rd(fname)
    # track namespace for book name
    ns=None
    for line in t.split('\n'):
        m=re.match(r'namespace CollatzConjecture\.(\S+)',line)
        if m: ns=m.group(1)
        m=MLEAF.search(line)
        if m:
            base,step,seed,per,cl=map(int,m.groups()[:5])
            out.append(dict(book=ns,const=base+step*seed,slope=step*per,clocks=cl,gates=gates(m.group(6))))
    return out
# (I) LowRowAffineCover leaves: ⟨seed, period, clocks, [gates]⟩ multi-line
def low_leaves(fname,base,stride):
    t=rd(fname); i=t.index('def book'); j=t.index('\n]',i); body=t[i:j]
    out=[]
    for m in re.finditer(r'⟨(\d+),\s*(\d+),\s*(\d+),\s*\[(.*?)\]\s*⟩',body,re.S):
        seed,per,cl=map(int,m.groups()[:3])
        out.append(dict(book=fname,const=base+stride*seed,slope=stride*per,clocks=cl,gates=gates(m.group(4))))
    return out
# height three pages: nodes ⟨seed,period,clock,fee,[edges]⟩, edge ⟨⟨⟨c,s⟩,cl,b⟩,none|some i⟩
EDGE=re.compile(r'⟨⟨⟨(\d+),\s*(\d+)⟩,\s*(\d+),\s*(true|false)⟩,\s*(none|some (\d+))⟩')
def h3_nodes():
    out=[]
    for x in 'ABCDEFG':
        t=rd('Row224HeightThreePage'+x)
        for m in re.finditer(r'⟨(\d+),(\d+),(\d+),(\d+),\[(.*?)\]⟩',t,re.S):
            seed,per,cl,fee=map(int,m.groups()[:4])
            ed=[(int(a),int(b),int(c),d=='true',None if e=='none' else int(f)) for a,b,c,d,e,f in EDGE.findall(m.group(5))]
            out.append(dict(book='h3',seed=seed,period=per,const=244+576*seed,slope=576*per,clocks=cl,fee=fee,edges=ed))
    return out
def h3_headers():
    t=rd('Row224HeightThreeIndex')
    return [tuple(map(int,m.groups())) for m in re.finditer(r'⟨(\d+),(\d+),(\d+),(\d+),\[\]⟩',t)]
