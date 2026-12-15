#!/usr/bin/env python3
"""Own reader for the B01 29-clock mask (kolpakov package, read as DATA only).

usage: python3 -I b01_read.py GRAPH.json paid29.bin.gz [--dump RAW] [--j J ...] [--spot N]

Bitmap format (learned by reading his mask.py, not by running it): 2^26 bytes; with
r = (R0 + RS*j) mod 2^29, bit position = (r mod 2^17)*4096 + (r >> 17), LSB-first in each byte.
A set bit says: on j = j0 + 2^29 n some left-component form and some right-component form of the
35-vertex graph have equal images after 29 shortcut steps, as affine functions of n.
"""
import sys, json, gzip, hashlib, random

def T(n):
    return (3*n+1)//2 if n & 1 else n//2

def Tk(n, k):
    for _ in range(k):
        n = (3*n+1)//2 if n & 1 else n//2
    return n

def load(graph_path, mask_path):
    G = json.loads(open(graph_path).read())
    with gzip.open(mask_path, 'rb') as f:
        data = f.read()
    return G, data

def contains(G, data, j):
    R0, RS = G['r']
    r = (R0 + RS*j) % (1 << 29)
    pos = (r % (1 << 17))*4096 + (r >> 17)
    return bool(data[pos >> 3] >> (pos & 7) & 1)

def witness(G, j, h):
    """first (left,right) pair with equal endpoints at n=0 and n=1 on j + 2^h n, clock h; else None"""
    R0, RS = G['r']
    def ends(f):
        a, b = f
        return (Tk(a*(R0+RS*j)+b, h), Tk(a*(R0+RS*(j+(1 << h)))+b, h))
    right = {}
    for f in G['right']:
        right.setdefault(ends(f), f)
    for f in G['left']:
        e = ends(f)
        if e in right:
            return {'left': f, 'right': right[e], 'clock': h, 'n0': e[0], 'n1': e[1]}
    return None

if __name__ == '__main__':
    a = sys.argv[1:]
    G, data = load(a[0], a[1])
    assert len(data) == 1 << 26
    cnt = sum(bin(x).count('1') for x in (int.from_bytes(data[i:i+4096], 'little') for i in range(0, len(data), 4096)))
    print('bitmap bytes', len(data), 'sha256', hashlib.sha256(data).hexdigest())
    print('set bits', cnt, '(stated 67594272)', 'OK' if cnt == 67594272 else 'MISMATCH')
    print('left', len(G['left']), 'right', len(G['right']), 'edges', len(G['edges']), 'r', G['r'])
    if '--dump' in a:
        open(a[a.index('--dump')+1], 'wb').write(data)
    js = [int(x) for i, x in enumerate(a) if i and a[i-1] == '--j']
    for j in js:
        w = witness(G, j, 29)
        print('j', j, 'in mask', contains(G, data, j), 'witness', json.dumps(w))
        assert bool(w) == contains(G, data, j)
    if '--spot' in a:
        n = int(a[a.index('--spot')+1]); rng = random.Random(20261215); bad = 0; hit = 0
        for _ in range(n):
            j = rng.randrange(1 << 60)
            w = witness(G, j, 29); c = contains(G, data, j)
            hit += c; bad += (bool(w) != c)
        print('spot', n, 'random j < 2^60: in mask', hit, 'disagreements', bad)
