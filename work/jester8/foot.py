import re,glob,pickle
books={}
for f in sorted(glob.glob('lean/Row314FootData0*.lean')):
    for m in re.finditer(r'def (b\d+_\d+) : List Gate := \[(.*?)\]\s*$',open(f).read(),re.M):
        books[m.group(1)]=[(int(a),int(b),int(c),d=='true') for a,b,c,d in re.findall(r'⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩',m.group(2))]
listed=set(re.findall(r'CompanionBook (b\d+_\d+)',open('lean/Row314FootData.lean').read()))
print(len(books),len(listed),listed<=set(books))
gates=sorted({(c,s) for n in listed for (c,s,_,_) in books[n]})
print('gates',sum(len(books[n]) for n in listed),'distinct',len(gates))
def v(n,p):
    k=0
    while n%p==0: n//=p;k+=1
    return k
bad=[g for g in gates if g[1]!=2**v(g[1],2)*3**v(g[1],3)]
print('non 2^a3^b slopes',len(bad))
own1=[g for g in gates if g[0]%576==82 and g[1]%576==0]
mixed=[g for g in gates if g[1]%576!=0]
print('own-one gates',len(own1),'slope not mult of 576',len(mixed), 'max a',max(v(s,2) for c,s in gates),'max b',max(v(s,3) for c,s in gates))
pickle.dump(gates,open('gates.pkl','wb'))
