import runpy, sys, io, contextlib
sys.argv=['census.py','src','24999058','21134460321792','/dev/null']
with contextlib.redirect_stdout(io.StringIO()):
    g=runpy.run_path('census.py')
nodes,header,pull,bad=g['nodes'],g['header'],g['pull'],g['bad']
T=g['target']
for i in (87,1960,1987):
    n,clock,deps,es=nodes[i]
    print(i,'header',header[i],'deps',deps)
    claims=[header[j] for j in deps if j in header]
    for form,j,back,prior in es:
        if prior is None:
            p=pull(form[0],form[1],T)
            if p: print('  prim',form,p)
        else:
            d=claims[prior]
            hits=[jj for jj in deps if header.get(jj)==d and bad[jj]]
            if hits: print('  via',form,'prior',prior,'to',hits)
# also: who has deps containing 87/1960/1987 and how many matching via
print([i for i,(n,c,deps,es) in nodes.items() if set(deps)&{87,1960,1987}][:30])
