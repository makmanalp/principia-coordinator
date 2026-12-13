"""Parse Row224HeightThreePage{A..G}.lean node lists (data only). Stdlib."""
import re, sys, json
NODE = re.compile(r'⟨(\d+),(\d+),(\d+),(\d+),\[(.*?)\]⟩', re.S)
EDGE = re.compile(r'⟨⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩,(none|some \d+)⟩')
def parse(path):
    txt = open(path, encoding='utf-8').read()
    out = []
    # rows blocks in order
    for blk in re.finditer(r'private def rows\d+ : List Node := \[(.*?)\]\n\nprivate theorem', txt, re.S):
        for m in NODE.finditer(blk.group(1)):
            s, p, c, f, body = m.groups()
            edges = []
            for e in EDGE.finditer(body):
                c0, c1, k, bw, ref = e.groups()
                edges.append(dict(c0=int(c0), c1=int(c1), k=int(k), bw=(bw == 'true'),
                                  ref=None if ref == 'none' else int(ref.split()[1])))
            out.append(dict(seed=int(s), period=int(p), clock=int(c), fee=int(f), edges=edges))
    return out
if __name__ == '__main__':
    d = sys.argv[1]
    allp = {P: parse(f'{d}/Row224HeightThreePage{P}.lean') for P in 'ABCDEFG'}
    for P, ns in allp.items():
        print(P, len(ns), sum(len(n['edges']) for n in ns))
    json.dump(allp, open(sys.argv[2], 'w'))
