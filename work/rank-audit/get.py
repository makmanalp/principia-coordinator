import sys,os,urllib.request,urllib.parse,concurrent.futures as cf
out=sys.argv[2]
def g(p):
    f=os.path.join(out,p.replace('/','_'))
    if os.path.exists(f) and os.path.getsize(f)>0: return 0
    for _ in range(3):
        try:
            r=urllib.request.Request("https://principia-math.com/api/collatz/file?path="+urllib.parse.quote(p)+"&raw=1",headers={"User-Agent":"curl/8.7.1"})
            b=urllib.request.urlopen(r,timeout=60).read()
            open(f,'wb').write(b); return 1
        except Exception as e: err=e
    print("FAIL",p,err); return 0
ps=[l.strip() for l in open(sys.argv[1]) if l.strip()]
with cf.ThreadPoolExecutor(10) as ex: print(sum(ex.map(g,ps)))
