import re,sys,json,glob
W='<repo>/work/lean-cc5135f0fdb9'
TOK=re.compile(r'\(|\)|\.two|\.three|\.leaf|"[^"]*"')
def parse(s):
    toks=TOK.findall(s); i=0
    def p():
        nonlocal i
        t=toks[i]
        if t=='(':
            i+=1; r=p(); assert toks[i]==')'; i+=1; return r
        i+=1
        if t=='.leaf': w=toks[i]; i+=1; return ('L',w[1:-1])
        if t=='.two': return ('2',p(),p())
        if t=='.three': return ('3',p(),p(),p())
        raise Exception(t)
    r=p(); return r
def ser(t):
    if t[0]=='L': return '(.leaf "%s")'%t[1]
    return '(.%s %s)'%('two' if t[0]=='2' else 'three',' '.join(ser(c) for c in t[1:]))
def size(t): return len(ser(t))
tree=parse(open('<repo>/work/think-ca6fb0bf7ccc/tree_e5b.txt').read())
# ryan pieces
ryan={}
for f in sorted(glob.glob(W+'/P*.lean')):
    s=open(f).read()
    for m in re.finditer(r'def (piece\d+) : Tree :=(.*?)theorem \1_valid : validTree 4096 \[2049\] \1 (\d+) (\d+) =',s,re.S):
        ryan[(int(m.group(3)),int(m.group(4)))]=(m.group(1),parse(m.group(2)),f[-8:-5])
LIM=int(sys.argv[1]) if len(sys.argv)>1 else 12000
pieces=[]  # (name,a,b,tree or None, ryanname)
def walk(t,a,b):
    if (a,b) in ryan:
        nm,rt,fl=ryan[(a,b)]; assert rt==t,(a,b); pieces.append(('R',a,b,nm,fl)); return ('P',nm)
    if (size(t)<=LIM and not any(a2%a==0 and 0<=b2-b<a2 and (b2-b)%a==0 for (a2,b2) in ryan)) or t[0]=='L':
        nm='q%03d'%(sum(1 for p in pieces if p[0]=='Q')+1); pieces.append(('Q',a,b,nm,t)); return ('P',nm)
    if t[0]=='2': return ('2',walk(t[1],2*a,b),walk(t[2],2*a,b+a))
    return ('3',walk(t[1],3*a,b),walk(t[2],3*a,b+a),walk(t[3],3*a,b+2*a))
skel=walk(tree,1,3)
print('ryan found',sum(1 for p in pieces if p[0]=='R'),'of',len(ryan))
q=[p for p in pieces if p[0]=='Q']
print('new pieces',len(q),'total size',sum(size(p[4]) for p in q))
print(sorted(size(p[4]) for p in q))
json.dump({'skel':skel,'q':[(p[3],p[1],p[2],ser(p[4])) for p in q],'r':[(p[3],p[1],p[2],p[4]) for p in pieces if p[0]=='R']},open('cut.json','w'))
