import json,sys,os,re
exec(open('verify.py').read().split("if __name__")[0])
# usage: mkdata.py outdir name=listfile ...
out=sys.argv[1]; os.makedirs(out,exist_ok=True)
d=json.load(open('../g20/data.json'))
U=d['Row314TwoFamilyIndependentOne.Used']
for a in sys.argv[2:]:
    nm,fn=a.split('=')
    rs=parse(open(fn).read())
    hit=[u for u in U if u[2].split('.')[-1]==nm]; assert len(hit)==1
    hit[0][1]=[[c,s] for (c,s),j,bw,dg,p in rs]
    print(nm,'replaced by',len(rs),'forms')
json.dump(d,open(out+'/data.json','w'))
for x in ('lean','py'):
    if not os.path.exists(out+'/'+x): os.symlink(os.path.abspath('../g20/'+x),out+'/'+x)
