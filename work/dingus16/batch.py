import sys,re,subprocess,os
exec(open('verify.py').read().split("if __name__")[0])
J=sys.argv[1]; names=sys.argv[2:]
chk={}
for l in open('checks.txt'):
    m=re.match(r'theorem \S+ : Book grade ⟨(\d+),(\d+)⟩ (\d+) (\d+) (\d+) (\S+)',l); chk[m[6]]=((int(m[1]),int(m[2])),int(m[4]),int(m[5]))
for nm in names:
    f,d,p=chk[nm]; X=endpoint(f,6); Y=endpoint(upper(f),6)
    v3=lambda n: 0 if n%3 else 1+v3(n//3)
    log='b_%s_%s.log'%(nm,J)
    cmd=['perl','-e','alarm 330; exec @ARGV','./bfs3b','78','24','34','8000000','300',str(X[0]),str(v3(X[1])),str(Y[0]),str(v3(Y[1])),str(f[0]),str(f[1]),str(d),J]
    subprocess.run(cmd,stdout=open(log,'w'),stderr=subprocess.DEVNULL)
    if 'FOUND' in open(log).read():
        r=subprocess.run(['python3','-I','mk.py',log,str(f[0]),str(f[1]),str(d),str(p)],capture_output=True,text=True).stdout
        open('new_%s_%s.txt'%(nm,J),'w').write(r.strip().split('\n')[-1])
        print(nm,f,d,p,r.split('\n')[0],flush=True)
    else: print(nm,f,d,p,'no path',flush=True)
