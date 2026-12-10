import json,sys,importlib.util,time,math,random
spec = importlib.util.spec_from_file_location("tree","<repo>/work/row224-low/treelib.py")
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
d=json.load(open("<repo>/work/row224-low/f19.json"))
J=d["J"];Vn=d["V_next"];lv=d["open_next"]
V=Vn-1
par=sorted(set(r%(18<<V) for r in lv))
print(J,Vn,len(lv),len(d["closed"]),"open at V=%d:"%V,len(par),flush=True)
random.seed(1)
cap=int(sys.argv[1]); k=int(sys.argv[2])
for r in random.sample(par,k):
    t=time.time()
    res=T.close(J,r,V,cap,True)
    ch,n,info=res
    print(r, "CLOSED len %d"%len(ch) if ch is not None else ("EXH" if n<0 else "CAP"), abs(n), info, "%.1fs"%(time.time()-t),flush=True)
