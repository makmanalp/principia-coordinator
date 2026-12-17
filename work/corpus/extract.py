#!/usr/bin/env python3 -I
"""Extract numbered statements and named constants from paper text (stdlib only).
Usage: extract.py <text.txt>            -> JSON {statements:[...], constants:[...]}
       extract.py --pdf <paper.pdf> <out.txt>   -> text via macOS PDFKit (tools/pdf2txt.js) or pdftotext if present
Untrusted input: only read as text; nothing is executed."""
import sys,re,json,shutil,subprocess,os
# Heading words as printed: Title case or ALL CAPS (OCR'd old journals), English plus the usual foreign forms.
# Lower-case in running text ("by theorem 3 we") is deliberately not matched. CANON maps each to the English kind.
CANON={'theorem':'Theorem','proposition':'Proposition','lemma':'Lemma','corollary':'Corollary','conjecture':'Conjecture',
       'claim':'Claim','problem':'Problem','teorema':'Theorem','theorema':'Theorem','th\u00e9or\u00e8me':'Theorem',
       'satz':'Theorem','proposici\u00f3n':'Proposition','lema':'Lemma','lemme':'Lemma','hilfssatz':'Lemma',
       'corolario':'Corollary','corollaire':'Corollary','korollar':'Corollary','conjetura':'Conjecture'}
KIND='('+'|'.join(sorted({w.capitalize() for w in CANON}|{w.upper() for w in CANON},key=len,reverse=True))+')'
STM=re.compile(r'(?m)^[\s\*#_]*'+KIND+r'\s+((?:[A-Z]\.)?(?:\d+(?:\.\d+)*[a-z]?|[IVX]+\b|[A-Z]\b|l\b(?=[.:])))[\s\.\:\(\)\-\u2014]*((?:(?!\n[\s\*#_]*'+KIND+r'\s+\S).){0,400})',re.S)  # body stops at the next heading
NUM=re.compile(r'(?<![\w.^/-])(\d{1,3}(?:,\d{3})+|\d{4,}(?:\.\d+)?|\d+\.\d{4,})(?![\w/^])')
def statements(t,maxn=60):
    out=[];seen=set()
    for m in STM.finditer(t):
        kind=CANON[m.group(1).lower()]
        num=m.group(2)
        if num=='l': num='1'  # OCR'd "COROLLARY l."
        k=(kind,num)
        if k in seen: continue
        body=' '.join(m.group(3).split())[:300]
        if len(body)<25: continue   # in-text references like "Theorem 3." are short
        seen.add(k); out.append({'kind':kind,'num':num,'text':body})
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
