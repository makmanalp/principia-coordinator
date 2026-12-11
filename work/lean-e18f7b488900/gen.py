import re, sys, json
DEP='<scratch>/dep/'
def lists(path, pat):
    s=open(path).read()
    out=[]
    for m in re.finditer(r'def ('+pat+r') : List \(([^)]*)\) := \[(.*?)\]\n', s, re.S):
        tups=re.findall(r'\(([0-9,]+)\)', m.group(3))
        out.append((m.group(1),[tuple(map(int,t.split(','))) for t in tups]))
    return out
cov=set(); certs=[]
for name,l in lists(DEP+'DirectedFourAddressGatesDeep.lean', r'm\d+_\d+'):
    m=int(name[1:].split('_')[0])
    for (k0,A,a) in l: certs.append((m,k0))
for name,l in lists(DEP+'DirectedFourAddressGatesNine.lean', r'n\d+'):
    for t in l: certs.append((19683,t[0]))
print(len(certs), file=sys.stderr)
for m,k0 in certs:
    for r in range(k0,19683,m): cov.add(r)
unc=[r for r in range(19683) if r not in cov]
print(len(unc), file=sys.stderr)
json.dump({'certs':certs,'unc':unc}, open('nine.json','w'))
