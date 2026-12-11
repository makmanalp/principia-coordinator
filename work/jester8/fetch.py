import sys,os,re,subprocess
root=sys.argv[1]; maxn=int(sys.argv[2])
seen=set(); q=[sys.argv[3]]; n=0
while q and n<maxn:
    m=q.pop(0)
    if m in seen: continue
    seen.add(m)
    path=m.replace('.','/')+'.lean'
    out=os.path.join(root,m.split('.')[-1]+'.lean')
    if not os.path.exists(out) or os.path.getsize(out)<50:
        subprocess.run(['curl','-s','--max-time','60','https://principia-math.com/api/collatz/file?path=%s&raw=1'%path,'-o',out]); n+=1
    try: s=open(out,errors='replace').read()
    except: continue
    imps=re.findall(r'^import\s+(Collatz\.\S+)',s,re.M)
    print(m.split('.')[-1],os.path.getsize(out),len(imps))
    q+=imps
print('left',len(q))
