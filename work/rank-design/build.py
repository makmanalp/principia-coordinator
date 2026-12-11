import re,json,sys
from math import gcd
D='<scratch>/d3/'
def rd(f): return open(D+f+'.lean').read()
G=r'⟨⟨(\d+), ?(\d+)⟩, ?(\d+), ?(?:true|false)⟩'
def leaves(txt):
    out=[]
    for m in re.finditer(r'⟨(\d+), ?(\d+), ?(\d+), ?\[((?:\s*'+G+r',?\s*)*)\]⟩',txt):
        gs=[(int(a),int(b)) for a,b,_ in re.findall(G,m[4])]
        out.append((int(m[1]),int(m[2]),gs))
    return out
def nodes3(txt):
    out=[]
    for m in re.finditer(r'⟨(\d+),(\d+),(\d+),(\d+),\[((?:\s*⟨'+G+r',(?:none|some \d+)⟩,?\s*)*)\]⟩',txt):
        gs=[(int(a),int(b)) for a,b,_ in re.findall(G,m[5])]
        out.append((int(m[1]),int(m[2]),gs,int(m[4])))
    return out
certs=[]  # dict(name, kind, a, s, gates)
def add(kind,base,step,L,src):
    for i,l in enumerate(L):
        certs.append(dict(name='%s[%s:%d mod %d]'%(kind,src,l[0],l[1]),kind=kind,a=base+step*l[0],s=step*l[1],gates=l[2]))
add('224h4',1108,1152,leaves(rd('Row224HeightFourCover')),'F4')
add('224h5',1684,2304,leaves(rd('Row224HeightFiveCover')),'F5')
add('224h6',2836,4608,leaves(rd('Row224HeightSixFullCover')),'F6')
add('224h7',532,9216,leaves(rd('Row224HeightSevenCover')),'F7')
for p in 'ABCD': add('224h3',244,576,nodes3(rd('Row224HeightThreePage'+p)),'P'+p)
add('303h5',523,576,leaves(rd('Row303HeightFiveMixedBook')),'MB')
add('303h5',523,576,leaves(rd('Row303HeightFiveFullCover')),'FC')
add('303h4',91,288,leaves(rd('ThreeHeightFourNewLeaves')),'NL')
add('303h4',91,288,leaves(rd('ThreeHeightFourGateCertificates')),'GC')
add('303h6',235,1152,leaves(rd('ThreeHeightSixFullRank')),'H6')
sa=json.load(open('sa.json'))
nm={'ownOne_stopped':'314own1','ownFour_stopped':'314own4','ownFive_stopped':'314own5','ownTwoSix_stopped':'314o2c6','ownTwoFive_stopped':'314o2c5','ownThree_stopped':'314own3','special_stopped':'314special'}
for k,v in sa.items():
    certs.append(dict(name=nm[k],kind='314',a=v['a'],s=v['s'],gates=[(g['c0'],g['K']) for g in v['gates']],excl=(6010930,9437184) if k=='ownTwoFive_stopped' else None))
def v2(x):
    n=0
    while x%2==0: x//=2;n+=1
    return n
def kind(c):
    if c%288==244:
        h=v2(56+72*(c//288)); return '224h%d'%h if h<8 else '224closed'
    if c%144==91:
        h=v2(3*c-1); return '303h%d'%h if h<7 else '303closed'
    if c%288==82:
        h=c//288
        if v2(46+162*h)>=6 or v2(56+216*h)>=7: return '314closed'
        return '314'
    return 'other'
# sanity: cert sources in right kind
from collections import Counter
bad=Counter()
for c in certs:
    ks={kind(c['a']+c['s']*u) for u in range(40)}
    if ks!={c['kind']}: bad[c['kind']+'->'+','.join(sorted(ks))]+=1
print('certs',Counter(c['kind'] for c in certs)); print('source mismatches',dict(bad))
json.dump(certs,open('certs.json','w'))
