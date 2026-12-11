import json,textwrap
D=json.load(open('cut.json'))
OUT='<repo>/work/lean-cc5135f0fdb9/'
CAP=14000
files=[];cur=[];sz=0
for p in D['q']:
    if cur and sz+len(p[3])>CAP: files.append(cur);cur=[];sz=0
    cur.append(p);sz+=len(p[3])
files.append(cur)
N=len(files)
def wrap(s):
    # break long line at spaces for readability; strings have no spaces
    return '\n'.join(textwrap.wrap(s,100,break_long_words=False,break_on_hyphens=False,subsequent_indent='    ',initial_indent='    '))
for k,fl in enumerate(files,1):
    src=[f'''import Collatz.Community.Ledger.CrestClassSuffices

namespace CollatzConjecture.CrestClassThinFiveB

open CrestClassSuffices TowerJumpIsCollatz

/-! Certificate pieces, file {k} of {N}, for the crests `c ≡ 2049 (mod 4096)` (2155-leaf tree of note
n-ff83474539, `bf.py 5 16 400000 1048576`, found by computer search by @mali; the pieces left over after
@ryanflynn's landed `CrestClassThinFiveP02`–`P06`). Each piece is a subtree checked by the kernel at its
own `(a, b)`. -/
''']
    for nm,a,b,t in fl:
        src.append(f'def {nm} : Tree :=\n{wrap(t)}\n\ntheorem {nm}_valid : validTree 4096 [2049] {nm} {a} {b} = true := by decide +kernel\n')
    src.append('end CollatzConjecture.CrestClassThinFiveB\n')
    open(OUT+'Q%02d.lean'%k,'w').write('\n'.join(src))
print(N,[sum(len(p[3]) for p in f) for f in files])
# combiner
def term(n,a,b):
    if n[0]=='P':
        nm=n[1]
        return ('CrestClassThinFive.' if nm.startswith('piece') else 'CrestClassThinFiveB.')+nm+'_valid'
    if n[0]=='2': return f'(vt2 (a := {a}) (b := {b}) {term(n[1],2*a,b)} {term(n[2],2*a,b+a)})'
    return f'(vt3 (a := {a}) (b := {b}) {term(n[1],3*a,b)} {term(n[2],3*a,b+a)} {term(n[3],3*a,b+2*a)})'
def tr(n):
    if n[0]=='P': return ('CrestClassThinFive.' if n[1].startswith('piece') else 'CrestClassThinFiveB.')+n[1]
    return '(.%s %s)'%('two' if n[0]=='2' else 'three',' '.join(tr(c) for c in n[1:]))
json.dump({'N':N,'tree':tr(D['skel']),'term':term(D['skel'],1,3)},open('comb.json','w'))
print(len(tr(D['skel'])),len(term(D['skel'],1,3)))
