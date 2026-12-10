#!/usr/bin/env python3
"""resume.py cert.json VMAX cap out.json  -- continue a tree.py run with 2 processes"""
import sys, json, time, importlib.util, os
from multiprocessing import Pool
spec = importlib.util.spec_from_file_location("tree", os.path.join(os.path.dirname(os.path.abspath(__file__)), "treelib.py"))
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
def work(args):
    J, r, V, cap = args
    ch, n = T.close(J, r, V, cap)
    return r, ch, n
if __name__ == "__main__":
    d = json.load(open(sys.argv[1])); VMAX = int(sys.argv[2]); cap = int(sys.argv[3]); outp = sys.argv[4]
    J = d["J"]; closed = d["closed"]; level = d["open_next"]; V = d["V_next"]; t0 = time.time()
    with Pool(2) as p:
        while V <= VMAX and level:
            nxt = []; nc = 0; exh = 0
            for r, ch, n in p.imap(work, [(J, r, V, cap) for r in level], chunksize=8):
                if ch is not None: closed.append({"r": r, "V": V, "chain": ch}); nc += 1
                else:
                    exh += n < 0; nxt += [r, r + 18 * (1 << V)]
            print(f"J={J} V={V} cap={cap} classes={len(level)} closed={nc} open={len(level)-nc} (exhausted {exh}) open_share={(len(level)-nc)/2**V:.5f} total_closed={len(closed)} t={time.time()-t0:.0f}s", flush=True)
            level = nxt; V += 1
            json.dump({"J": J, "closed": closed, "open_next": level, "V_next": V}, open(outp, "w"))
