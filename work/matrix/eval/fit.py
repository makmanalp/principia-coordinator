import json,math,sys
for ln in open(sys.argv[1]):
    ln=ln.strip()
    if not ln.startswith('{'): continue
    c=json.loads(ln)
    t=c['counts'].get('table')
    if not t: print(c['control'],c['verdict']); continue
    pts=[r for r in t if r[1]>0]
    xs=[math.log(r[0]) for r in pts]; ys=[math.log(r[1]) for r in pts]
    n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
    sl=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
    # last-half slope
    h=pts[len(pts)//2:]; sl2=(math.log(h[-1][1])-math.log(h[0][1]))/(math.log(h[-1][0])-math.log(h[0][0]))
    print(c['control'],c['verdict'],'slope %.3f last-half %.3f'%(sl,sl2),[r[1] for r in t],'share@max %.4f'%(t[-1][1]/t[-1][0]))
