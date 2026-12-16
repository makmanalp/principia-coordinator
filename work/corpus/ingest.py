"""Add fetched PDFs to the library via ./p lib add (sequential). Writes lib map json: node key -> text.txt path."""
import json,os,subprocess,sys,re
SP=sys.argv[1]
nodes=json.load(open(SP+'/nodes.json'))
mp=json.load(open(SP+'/libmap.json')) if os.path.exists(SP+'/libmap.json') else {}
for l in open(SP+'/fetch.tsv'):
    k,res,path=l.rstrip('\n').split('\t')
    if k in mp or k not in nodes or not res.startswith('pdf') or not path: continue
    w=nodes[k]
    lk=('arxiv-'+re.sub(r'[/]','_',re.sub(r'v\d+$','',w['arxiv']))) if w['arxiv'] else 'oa-'+re.sub(r'[^a-z0-9]+','-',k.lower()).strip('-')
    d=f'work/library/{lk}'
    if not os.path.exists(d+'/text.txt'):
        au=', '.join((w['authors'] or [])[:3])
        c=f"{au} ({w['year']}) {w['title']}; "+(f"arXiv:{w['arxiv']}" if w['arxiv'] else ('doi:'+w['doi'] if w['doi'] else 'OpenAlex '+k))+" [corpus snowball, abstract-level only]"
        r=subprocess.run(['./p','lib','add',lk,path,c],capture_output=True,text=True,timeout=300)
        if r.returncode: print('FAIL',lk,r.stderr[-200:]); continue
    mp[k]=d+'/text.txt'
    json.dump(mp,open(SP+'/libmap.json','w'))
print(len(mp))
