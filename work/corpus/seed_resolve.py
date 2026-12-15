import json,sys,re
sys.path.insert(0,'work/corpus')
import oa
S='<scratch>/ids.json'
d=json.load(open(S))
out={}
def batch(keys,mk):
    for i in range(0,len(keys),40):
        ch=keys[i:i+40]
        r=oa.works('doi:'+'|'.join(mk(k) for k in ch),per=100)
        for w in r.get('results',[]): 
            s=oa.short(w); out[s['oa']]=s; s['seedkeys']=[]
        print(i,len(out),file=sys.stderr)
batch(sorted(d['ax']),lambda k:'https://doi.org/10.48550/arxiv.'+k)
batch(sorted(d['doi']),lambda k:'https://doi.org/'+k)
json.dump(out,open('<scratch>/seedraw.json','w'))
print(len(out))
