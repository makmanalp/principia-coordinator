"""Extract /EmbeddedFile streams from a PDF (stdlib only). Usage: extract_pdf.py PDF OUTDIR
Reads the PDF as data; writes each embedded stream as embedded_<k>.bin (decompressed if FlateDecode)."""
import re, sys, zlib, os, hashlib

pdf = open(sys.argv[1], 'rb').read()
out = sys.argv[2]
os.makedirs(out, exist_ok=True)
k = 0
for m0 in re.finditer(rb'/Type\s*/EmbeddedFile\b', pdf):
    so = pdf.index(b'stream', m0.end())
    d = pdf[pdf.rindex(b' obj', 0, m0.start()):so]
    st = so + len(b'stream')
    st += 2 if pdf[st:st+2] == b'\r\n' else 1
    class M: pass
    m = M(); m.end = (lambda st=st: st)
    lm = re.search(rb'/Length\s+(\d+)(\s+0\s+R)?', d)
    start = m.end()
    if lm and not lm.group(2):
        raw = pdf[start:start + int(lm.group(1))]
    else:
        raw = pdf[start:pdf.index(b'endstream', start)]
    data = zlib.decompress(raw) if b'FlateDecode' in d else raw
    name = os.path.join(out, 'embedded_%d.bin' % k)
    open(name, 'wb').write(data)
    print(name, len(data), hashlib.sha256(data).hexdigest(), d[:200])
    k += 1
# file specs (names)
for m in re.finditer(rb'/F\s*\(([^)]*)\)|/UF\s*\(([^)]*)\)', pdf):
    print('filespec name:', m.group(0)[:120])
