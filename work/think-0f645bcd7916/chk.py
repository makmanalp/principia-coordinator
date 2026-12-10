K=7;out=[]
for B in range(10,300001,144):
    if B<K: continue
    M=B*B;w=B//K
    for arm,x in ((0,B),(1,9*B-1)):
        v=x;j=0
        while True:
            if v<=w: break
            n=(3*v+1)//2 if v&1 else v//2
            if n>M: out.append("ESC B=%d arm=%d step=%d e=%d"%(B,arm,j,v)); break
            v=n;j+=1
open('py_small.txt','w').write("\n".join(out)+"\n")
