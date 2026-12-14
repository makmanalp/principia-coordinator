# data-only extractor for /EmbeddedFile streams (stdlib). usage: python3 -I pdfembed.py in.pdf outdir
import re,sys,zlib,os
b=open(sys.argv[1],'rb').read(); out=sys.argv[2]; os.makedirs(out,exist_ok=True)
i=0
for m in re.finditer(rb'(\d+) 0 obj\s*<<(.*?)>>\s*stream\r?\n',b,re.S):
    d=m.group(2)
    if b'EmbeddedFile' not in d: continue
    L=re.search(rb'/Length (\d+)',d)
    start=m.end(); n=int(L.group(1)); raw=b[start:start+n]
    try: data=zlib.decompress(raw) if b'FlateDecode' in d else raw
    except Exception as e: print('fail',e); data=raw
    fn=os.path.join(out,'embedded_%d.bin'%i); open(fn,'wb').write(data); i+=1
    print(m.group(1),d[:200],len(raw),len(data),data[:8])
for m in re.finditer(rb'/(?:F|UF) ?\((.*?)\)',b): print('name',m.group(1))
