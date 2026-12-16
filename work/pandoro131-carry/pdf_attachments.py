"""Extract embedded files from a PDF (stdlib only). Usage: python3 -I pdf_attachments.py in.pdf outdir
Treats the PDF as data: finds /Filespec names and /EmbeddedFile streams, inflates FlateDecode."""
import re, sys, zlib, os
pdf = open(sys.argv[1], 'rb').read(); out = sys.argv[2]; os.makedirs(out, exist_ok=True)
objs = {}
for m in re.finditer(rb'(\d+)\s+0\s+obj(.*?)endobj', pdf, re.S):
    objs[int(m.group(1))] = m.group(2)
def stream(body):
    m = re.search(rb'stream\r?\n(.*)endstream', body, re.S)
    if not m: return None
    data = m.group(1)
    lm = re.search(rb'/Length\s+(\d+)(\s+0\s+R)?', body)
    if lm and not lm.group(2): data = data[:int(lm.group(1))]
    if b'FlateDecode' in body.split(b'stream')[0]:
        data = zlib.decompressobj().decompress(data)
    return data
for n, body in objs.items():
    if b'/Filespec' in body:
        nm = re.search(rb'/(?:UF|F)\s*\(([^)]*)\)', body)
        ef = re.search(rb'/EF\s*<<\s*/F\s+(\d+)\s+0\s+R', body)
        if nm and ef:
            name = os.path.basename(nm.group(1).decode('latin1'))
            data = stream(objs[int(ef.group(1))])
            open(os.path.join(out, name), 'wb').write(data)
            print(name, len(data))
