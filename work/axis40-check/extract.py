"""Extract embedded files from an untrusted PDF (no PDF library), then unzip safely.
usage: python3 -I extract.py PDF OUTDIR EXPECTED_ZIP_SHA256
Parses 'N 0 obj << ... >> stream ... endstream' objects whose dictionary has /Type /EmbeddedFile, inflates
/FlateDecode, keeps the blob whose sha256 matches, and extracts it with zipfile, rejecting absolute or '..' paths
and symlinks. Nothing is executed."""
import hashlib, os, re, sys, zipfile, zlib, io

pdf, out, want = sys.argv[1], sys.argv[2], sys.argv[3].lower()
data = open(pdf, 'rb').read()
print('pdf bytes', len(data), 'sha256', hashlib.sha256(data).hexdigest())
found = None
for m in re.finditer(rb'(?m)^(\d+)\s+(\d+)\s+obj\s*(<<(?:(?!endobj).)*?>>)\s*stream\r?\n', data, re.S):
    d = m.group(3)
    if b'/EmbeddedFile' not in d:
        continue
    L = re.search(rb'/Length\s+(\d+)(\s+\d+\s+R)?', d)
    start = m.end()
    if L and not L.group(2):
        raw = data[start:start + int(L.group(1))]
    else:
        raw = data[start:data.index(b'endstream', start)].rstrip(b'\r\n')
    blob = zlib.decompress(raw) if b'/FlateDecode' in d else raw
    h = hashlib.sha256(blob).hexdigest()
    print('embedded obj', m.group(1).decode(), 'len', len(blob), 'sha256', h)
    if h == want:
        found = blob
if found is None:
    sys.exit('no embedded file with the expected sha256')
os.makedirs(out, exist_ok=True)
z = zipfile.ZipFile(io.BytesIO(found))
for info in z.infolist():
    n = info.filename
    if n.startswith('/') or '\\' in n or any(p == '..' for p in n.split('/')) or (info.external_attr >> 16) & 0o170000 == 0o120000:
        sys.exit('unsafe member: %r' % n)
for info in z.infolist():
    z.extract(info, out)
    print('%10d %s' % (info.file_size, info.filename))
