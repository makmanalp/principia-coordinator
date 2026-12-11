import sys,re,os,subprocess,json,time
d=sys.argv[1]; root=sys.argv[2]
sizes={f['path']:f['size'] for f in json.load(open(os.path.join(os.path.dirname(d.rstrip('/')),'files.json')))['files']}
todo=[root]; seen={root}; tot=0; n=0; miss=[]
while todo:
    m=todo.pop(0); p=m.replace('.','/')+'.lean'
    f=os.path.join(d,m.split('.')[-1]+'.lean')
    if p not in sizes: miss.append(m); continue
    for k in range(5):
        if os.path.exists(f) and os.path.getsize(f)>=min(sizes[p],200) and not open(f,errors='replace').read(11).startswith(('error code','{"error"')): break
        subprocess.run(['curl','-s','https://principia-math.com/api/collatz/file?path=%s&raw=1'%p,'-o',f]); time.sleep(0.3+k*3)
    t=open(f,errors='replace').read(); tot+=len(t); n+=1
    for i in re.findall(r'^import (Collatz\.\S+)',t,re.M):
        if i not in seen: seen.add(i); todo.append(i)
    if n%100==0: print(n,tot,len(todo),flush=True)
print('DONE',n,tot,'missing',miss[:20])
