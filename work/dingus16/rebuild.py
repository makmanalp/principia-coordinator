import re,glob,sys,math
src=open('mk.py').read(); exec(src[:src.index("if __name__=='__main__'")])
chk={}
for l in open('checks.txt'):
    m=re.match(r'theorem \S+ : Book grade ⟨(\d+),(\d+)⟩ (\d+) (\d+) (\d+) (\S+)',l); chk[m[6]]=((int(m[1]),int(m[2])),int(m[4]),int(m[5]))
for log in sorted(glob.glob('b_*_*.log')):
    m=re.match(r'b_(\w+?_\d+)_(\d+)\.log',log); nm,J=m[1],m[2]
    if 'FOUND' not in open(log).read(): print(nm,J,'no path'); continue
    f,d,p=chk[nm]; rs,ok=build(log,f,6,d,p)
    six=sum(1 for r in rs if r[3]==0); 
    print(nm,J,'caller',f,'grade',d,'period',p,'replay',ok,'tickets',len(rs),'six',six,'own1',len(rs)-six,'min clocks',min(r[1] for r in rs),'max log2(c/B) %.1f'%max(math.log2(r[0][0]/f[0]) for r in rs))
    if ok: open('new_%s_%s.txt'%(nm,J),'w').write(lean(rs))
