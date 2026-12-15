import sys,re,collections
rows=collections.defaultdict(lambda: collections.Counter()); per_e=collections.defaultdict(lambda: collections.Counter())
st={}
for fn in sys.argv[1:]:
    for line in open(fn):
        if not line.startswith('S '): continue
        d=dict(t.split('=') for t in line.split()[1:]); d={k:int(v) for k,v in d.items()}
        k=d['k']
        for key in ('tot','oM','oMF','oMFS','open','ND','openND','openNoGD','ndM','ndF','ndB','searched','ovf','anom'): rows[k][key]+=d[key]; per_e[(d['e'],k)][key]+=d[key]
        rows[k]['states']+=1
        st[(d['e'],d['D'],k)]=d
prev=None
print("k states  open(M)  open(M+F) open(M+F+S) open(all) factor | ND share  open&ND/open  open&noGD/open | ND closed: M F back | searched")
for k in sorted(rows):
    r=rows[k]; T=r['tot']; o=r['open']/T
    fac = (o/prev) if prev else float('nan'); prev=o
    print(f"{k:2d} {r['states']:4d}  {r['oM']/T:.5f}  {r['oMF']/T:.5f}  {r['oMFS']/T:.5f}  {o:.5f}  {fac:.4f} | {r['ND']/T:.5f}  {r['openND']/max(1,r['open']):.4f}  {r['openNoGD']/max(1,r['open']):.4f} | {r['ndM']} {r['ndF']} {r['ndB']} of {r['ND']} | {r['searched']} ovf={r['ovf']} anom={r['anom']}")
K=max(rows)
print("per e at k=%d: "%K + "; ".join(f"e={e}: open {per_e[(e,K)]['open']/per_e[(e,K)]['tot']:.4f}" for e in range(4) if (e,K) in per_e))
ss=sorted(((d['open']/d['tot'],e,D) for (e,D,k),d in st.items() if k==K))
print("lowest open share:", [(f"{o:.3f}",e,D) for o,e,D in ss[:8]])
print("highest open share:", [(f"{o:.3f}",e,D) for o,e,D in ss[-8:]])
