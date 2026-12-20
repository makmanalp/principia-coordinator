"""Pure helper for `snow.py hop3 --since DATE`: which snow.json nodes were first seen on/after DATE (per added.tsv) and not yet expanded."""
import io
import pathlib
import os,datetime
def load_added(path):
    """added.tsv: key<TAB>first-seen date (keys: doi / arXiv id / OpenAlex id, any case) -> {lowercase key: date}."""
    A={}
    if os.path.exists(path):
        for l in io.StringIO(pathlib.Path(path).read_text(encoding='utf-8')):
            if '\t' in l:
                k,d=l.rstrip('\n').split('\t')[:2]; A.setdefault(k.strip().lower(),d.strip())
    return A
def first_seen(w,A):
    """earliest recorded date for a node (matched by OpenAlex id, doi or arXiv id), or None."""
    ids=[w.get('oa'),w.get('doi'),w.get('arxiv')]
    ds=[A[i.lower().replace('https://doi.org/','')] for i in ids if i and i.lower().replace('https://doi.org/','') in A]
    return min(ds) if ds else None
def new_candidates(nodes,done,A,since):
    """OpenAlex ids (W...) first seen >= since (ISO date) and not already hop-expanded (h1/h2/h3). Sorted for a stable order."""
    datetime.date.fromisoformat(since)
    out=[]
    for o,w in nodes.items():
        if not o.startswith('W') or w.get('tier','core')=='fringe': continue  # fringe is never expanded
        d=first_seen(dict(w,oa=o),A)
        if d and d>=since and not any(p+o in done for p in ('h1:','h2:','h3:')): out.append(o)
    return sorted(out)
