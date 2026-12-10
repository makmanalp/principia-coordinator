"""Assert the two posted ranks edge by edge, with the landed uniform bound 24583 for TriplingProfile214Seven."""
import re,runpy,io,contextlib
with contextlib.redirect_stdout(io.StringIO()): g=runpy.run_path('graph.py')
cv=g['covers']
def chk(lam,idx,seven):
    n=0
    for i in idx:
        c=cv[i]
        for y,(r,_) in c['buy'].items(): assert lam.get(y,1)*r<lam[c['T']],(i,y); n+=1
    if seven:
        for y in ('213','224','235','303','313','314','325'): assert 24583*lam.get(y,1)<=lam['214']; n+=1
    C=max(lam.values()); assert C==lam['214']; print('ok',n,'inequalities; C =',C,'; 152C =',152*C)
A={'325':6145,'314':6473,'313':6293144,'213':11456658863}; A['214']=24583*A['213']
chk(A,[13,11,9,1,4,3],True)          # base 224,235,303
A2=dict(A); del A2['314']; chk(A2,[13,9,1,4],False)   # same with (3;1,4) charged: only 314-free covers
B={'325':3641,'235':2796378,'313':1073822645,'213':2199218857986}; B['214']=24583*B['213']
chk(B,[14,6,7,8,0,3],True)           # base 224,303,314
