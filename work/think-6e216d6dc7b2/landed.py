# residues q mod 13122 covered by the three landed height-two books (parsed from the fetched Lean sources)
import re
def strips():
    t=open('<repo>/work/think-6e216d6dc7b2/HeightTwoLargeBook.lean').read()
    return [(int(a),int(b)) for a,b in re.findall(r'⟨(\d+),(\d+),\d+,\d+,\d+,\d+,\d+,\d+,(?:true|false)⟩',t)]
def leaves(name):
    t=open('<repo>/work/think-6e216d6dc7b2/%s.lean'%name).read()
    return [(int(b),int(a)) for a,b in re.findall(r'^\s*⟨(\d+), ?(\d+), ?\d+, ?\[',t,re.M)]
def covered():
    L=strips(); C=leaves('HeightTwoChainBook'); W=leaves('HeightTwoWideBook')
    for nm,x in (('large',L),('chain',C),('wide',W)):
        assert all(13122%p==0 for p,_ in x),nm
    cov=[False]*13122
    for p,s in L+C+W:
        for q in range(s,13122,p): cov[q]=True
    return cov,(len(L),len(C),len(W))
if __name__=="__main__":
    cov,n=covered()
    print("books",n,"covered mod 13122:",sum(cov),"of 13122 =",sum(cov)/13122, "(note says 845545/1679616 =",845545/1679616,")")
    full=[r for r in range(2187) if all(cov[r+2187*i] for i in range(6))]
    part=[r for r in range(2187) if any(cov[r+2187*i] for i in range(6)) and r not in set(full)]
    print("classes mod 2187: fully covered",len(full),"partly",len(part),"untouched",2187-len(full)-len(part))
    print("625:",[cov[625+2187*i] for i in range(6)])
