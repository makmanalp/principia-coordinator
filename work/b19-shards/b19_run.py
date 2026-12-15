#!/usr/bin/env python3
"""Chunked, resumable driver for b19_fast.  One line per finished chunk is appended to OUT.

usage: python3 -I b19_run.py BIN GRID.txt R OUT [--literal] [--logchunk 24] [--bits 29]
At the end (all chunks present) prints the total line: 1024+R 29 #OLD #NEW.
"""
import sys, subprocess, os, time

def main():
    a = sys.argv[1:]
    binp, grid, r, out = a[0], a[1], int(a[2]), a[3]
    lc = int(a[a.index('--logchunk')+1]) if '--logchunk' in a else 24
    bits = int(a[a.index('--bits')+1]) if '--bits' in a else 29
    extra = ['--literal'] if '--literal' in a else []
    done = {}
    if os.path.exists(out):
        for line in open(out):
            w = line.split()
            if len(w) == 7 and w[4] == 'k':
                done[(int(w[5]), int(w[6]))] = (int(w[0]), int(w[2]), int(w[3]))
    t0 = time.time()
    for c in range(1 << (bits - lc)):
        k0, k1 = c << lc, (c + 1) << lc
        if (k0, k1) in done:
            continue
        res = subprocess.run([binp, grid, str(r), str(k0), str(k1)] + extra, capture_output=True, text=True, check=True)
        line = res.stdout.strip().split('\n')[0]
        w = line.split()
        assert len(w) == 7 and int(w[5]) == k0 and int(w[6]) == k1, line
        with open(out, 'a') as f:
            f.write(line + '\n')
        done[(k0, k1)] = (int(w[0]), int(w[2]), int(w[3]))
        print('chunk', c, line, 'elapsed %.0fs' % (time.time() - t0), flush=True)
    assert len(done) == 1 << (bits - lc)
    sid = {v[0] for v in done.values()}
    assert len(sid) == 1
    old = sum(v[1] for v in done.values()); new = sum(v[2] for v in done.values())
    print('TOTAL', sid.pop(), bits, old, new, 'mode', 'literal' if extra else 'fast', 'seconds_this_run %.0f' % (time.time() - t0), flush=True)

if __name__ == '__main__':
    main()
