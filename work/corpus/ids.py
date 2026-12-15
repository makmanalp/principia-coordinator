import re,glob,collections,sys
files=glob.glob('work/library/INDEX.md')+glob.glob('docs/*.md')+glob.glob('docs/dossiers/*.md')+glob.glob('work/lit*/**/*.md',recursive=True)+glob.glob('work/lit*.md')+glob.glob('work/library/*/summary.md')+glob.glob('WORKER.md')
ax=collections.defaultdict(set);doi=collections.defaultdict(set);zen=collections.defaultdict(set)
for f in files:
    t=open(f,errors='ignore').read()
    for m in re.finditer(r'(?i)arxiv[:\s./abs]*\s*((?:\d{4}\.\d{4,5})|(?:math/\d{7}))',t): ax[m.group(1)].add(f)
    for m in re.finditer(r'arxiv\.org/(?:abs|pdf)/(\d{4}\.\d{4,5}|math/\d{7})',t): ax[m.group(1)].add(f)
    for m in re.finditer(r'\b(10\.\d{4,9}/[^\s)\]>,;"\']+)',t): doi[m.group(1).rstrip('.')].add(f)
    for m in re.finditer(r'zenodo[./a-z]*?(\d{6,9})',t,re.I): zen[m.group(1)].add(f)
print(len(files),len(ax),len(doi),len(zen))
import json
json.dump({'ax':{k:sorted(v) for k,v in ax.items()},'doi':{k:sorted(v) for k,v in doi.items()},'zen':{k:sorted(v) for k,v in zen.items()}},open('<scratch>/ids.json','w'))
