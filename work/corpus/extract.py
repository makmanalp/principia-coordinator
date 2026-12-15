#!/usr/bin/env python3 -I
"""Extract numbered statements and named constants from paper text (stdlib only).
Usage: extract.py <text.txt>            -> JSON {statements:[...], constants:[...]}
       extract.py --pdf <paper.pdf> <out.txt>   -> text via macOS PDFKit (tools/pdf2txt.js) or pdftotext if present
Untrusted input: only read as text; nothing is executed."""
import sys,re,json,shutil,subprocess,os
KIND=r'(Theorem|Proposition|Lemma|Corollary|Conjecture|Claim|Problem)'
STM=re.compile(r'(?m)^[\s\*#_]*'+KIND+r'\s+((?:[A-Z]\.)?\d+(?:\.\d+)*[a-z]?)\b[\s\.\:\(\)\-—]*(.{0,400})',re.S)
NUM=re.compile(r'(?<![\w.^/-])(\d{1,3}(?:,\d{3})+|\d{4,}(?:\.\d+)?|\d+\.\d{4,})(?![\w/^])')
def statements(t,maxn=60):
    out=[];seen=set()
    for m in STM.finditer(t):
        k=(m.group(1),m.group(2))
        if k in seen: continue
        body=' '.join(m.group(3).split())[:300]
        if len(body)<25: continue   # in-text references like "Theorem 3." are short
        seen.add(k); out.append({'kind':m.group(1),'num':m.group(2),'text':body})
        if len(out)>=maxn: break
    return out
def constants(t,maxn=40):
    c=[];seen=set()
    for m in NUM.finditer(t):
        s=m.group(1)
        if re.fullmatch(r'(19|20)\d\d',s): continue
        if s in seen: continue
        seen.add(s); c.append(s)
        if len(c)>=maxn: break
    return c
def pdf2txt(pdf,out):
    if shutil.which('pdftotext'):
        subprocess.run(['pdftotext','-layout',pdf,out],check=True,timeout=120); return
    here=os.path.dirname(os.path.abspath(__file__))
    js=os.path.join(here,'..','..','tools','pdf2txt.js')
    subprocess.run(['osascript','-l','JavaScript',js,pdf,out],check=True,timeout=180)
if __name__=='__main__':
    if sys.argv[1]=='--pdf': pdf2txt(sys.argv[2],sys.argv[3])
    else:
        t=open(sys.argv[1],errors='ignore').read()
        print(json.dumps({'statements':statements(t),'constants':constants(t)},indent=1))
