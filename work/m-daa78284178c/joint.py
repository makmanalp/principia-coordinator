import sys; sys.path.insert(0,'<repo>/work/m-daa78284178c')
import arm
col={}
arm.W=16
arm.search('U',int(sys.argv[1]),40,int(sys.argv[2]),True,None,False,col)
res=[]
for n in sorted(col):
    cls={}
    for (p,q,r),path in col[n]: cls.setdefault(r,path)
    print('upper level',n,'label classes',len(cls),flush=True)
    for r,path in cls.items():
        m,lab,best=arm.search('L',n+int(sys.argv[3]),40,3000,True,None,False,None,(r,n))
        if m is not None:
            (p,q,r2),lp=lab[0]
            res.append((m,n,r,r2,path,lp))
    if res: break
res.sort()
for x in res[:6]: print(x)
print(len(res))
