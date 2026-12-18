import runpy, sys
sys.argv=['census.py','src','24999058','21134460321792','/dev/null']
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    g=runpy.run_path('census.py')
nodes,endpoint,upper=g['nodes'],g['endpoint'],g['upper']
bad=0; tot=0
for i,(n,clock,deps,es) in nodes.items():
    v=endpoint(n[0],clock)
    for form,j,back,prior in es:
        entry=endpoint(upper(form) if back else form, j)
        tot+=1
        if entry!=v: bad+=1
        v=endpoint(form if back else upper(form), j)
    if v!=endpoint(upper(n[0]),clock): bad+=1000000
print('edges',tot,'mismatch',bad)
