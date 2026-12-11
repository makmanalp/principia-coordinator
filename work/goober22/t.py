"""Title search over work/goober22/index.tsv: python3 -I t.py <regex> [max] [minsize] -> count + sample (largest bodies, then time order)."""
import sys,re
rx=re.compile(sys.argv[1],re.I); mx=int(sys.argv[2]) if len(sys.argv)>2 else 12; ms=int(sys.argv[3]) if len(sys.argv)>3 else 0
rows=[l.rstrip('\n').split('\t') for l in open('work/goober22/index.tsv')]
hit=[r for r in rows if rx.search(r[6]) and int(r[5])>=ms and not r[6].lower().startswith(('claim','formalize','missing step','find ','prove ','land '))]
import collections
print('##',sys.argv[1],len(hit),'by day',dict(sorted(collections.Counter(r[0][8:10] for r in hit).items())))
pick=sorted(sorted(hit,key=lambda r:-int(r[5]))[:mx])
for r in pick: print(r[0][5:16],r[1],r[2][:14],r[5],r[6][:135],sep=' | ')
