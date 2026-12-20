import re,sys,ast
F={'d22':'log/lean_cache/files/89ba5dd812d7b60882dc39358d664f6c3b22d1f7bd1c51c5fc782288abda489f.lean','ad':'log/lean_cache/files/ee828f76dc1ef76dac44e76ba24fa16c3f140171558a8a0f2425f3e1af27e800.lean'}
cases=ast.literal_eval(open('work/lean-b7b96ada66d4/cases.txt').read())
for tag,_,i,a,d in cases:
    txt=open(F[tag]).read()
    m=re.search(r'def case_2815_%d : Chain := ⟨⟨(\d+),(\d+)⟩,\d+,\[(.*?)\],\d+⟩'%i,txt)
    cc,cs=int(m[1]),int(m[2])
    dd=(cs//1391569403904).bit_length()-1
    assert cs==1391569403904*2**dd and cc==362313774226+1391569403904*a,(tag,i)
    hops=[(int(x),int(y)) for x,y in re.findall(r'⟨⟨(\d+),(\d+)⟩,\w+,\d+,\d+⟩',m[3])]
    res=[]
    for c,s in hops:
        A = c==181156887442+695784701952*a and s==695784701952*2**dd
        B = c==128968133266+495338913792*a and s==495338913792*2**dd
        res.append('A' if A else 'B' if B else '?%d,%d'%(c,s))
    print(tag,i,a,dd,res)
