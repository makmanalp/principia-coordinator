import sys,json,re,base64,lzma,os,hashlib
f,nid,out=sys.argv[1:4]
t=json.load(open(f))
t=json.dumps(t) if not isinstance(t,str) else t
t=t.encode().decode('unicode_escape') if False else t
i=t.find('id=\\"%s'%nid)
if i<0: i=t.find('id="%s'%nid)
m=re.search(r'\\"data\\":\\"([A-Za-z0-9+/=]+)',t[i:]) or re.search(r'"data":"([A-Za-z0-9+/=]+)',t[i:])
raw=base64.b64decode(m.group(1)); print(hashlib.sha256(raw).hexdigest())
d=json.loads(lzma.decompress(raw))
for k,v in d.items():
    p=os.path.join(out,os.path.basename(k)); open(p,'w').write(v); print(p,len(v),v.count('\n'))
