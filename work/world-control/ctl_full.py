#!/usr/bin/env python3 -I
"""Negative controls for world_replay_full.py (Pandoro63): each corrupted copy of one cylinder must be flagged.
usage: ctl_full.py STAGE_DIR r/a"""
import copy
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import world_replay_full as W  # our own module


def load(src, cyl):
    hdr = {}
    for (c1, h), (c2, lab), (c3, lv), (c4, wt) in zip(W.gen_helpers(src + "/helpers.tsv.gz", False, hdr),
                                                      W.gen_sections(src + "/labels.txt.gz", False, "labels"),
                                                      W.gen_leaves(src + "/leaves.txt.gz", False),
                                                      W.gen_sections(src + "/witness.txt.gz", False, "witness")):
        if c1 == cyl:
            return hdr["A"], hdr["S"], h, lab, lv, wt
    raise SystemExit("cylinder not found")


def main():
    src, cyl = sys.argv[1], sys.argv[2]
    A, S, h, lab, lv, wt = load(src, cyl)
    worlds = [(-1, 6), (5, 6)]
    base = W.do_cyl(cyl, A, S, h, lab, lv, wt, worlds, 30, True)
    print("clean:", base["bad"] or "no flags")
    # 1 hop step count changed
    wt1 = copy.deepcopy(wt)
    li = next(i for i, (_, ch) in enumerate(wt1) if ch and ch[0][2] > 1)
    u, v, t, ca, cb = wt1[li][1][0]
    wt1[li][1][0] = (u, v, t - 1, ca, cb)
    # 2 helper offset +1
    h2 = list(h)
    x = list(h2[0]); x[6] += 1; h2[0] = tuple(x)
    # 3 one leaf dropped (and its witness)
    lv3, wt3 = lv[1:], wt[1:]
    # 4 label value of a used label shifted by 2^60 * 3^k (same parities for 60 steps, different class form? no: identical mod 2^60)
    lab4 = copy.deepcopy(lab)
    u0 = wt[0][1][0][0]
    a0, k0, c0 = lab4[1 + u0]
    lab4[1 + u0] = (a0 + 1, k0, c0)
    for name, args in [("hop t-1", (h, lab, lv, wt1)), ("helper a+1", (h2, lab, lv, wt)), ("leaf dropped", (h, lab, lv3, wt3)),
                       ("label a+1", (h, lab4, lv, wt))]:
        r = W.do_cyl(cyl, A, S, *args, worlds, 30, True)
        wf = {d: {k: v for k, v in x["stats"].items() if "FAIL" in k} for d, x in r.get("worlds", {}).items()}
        print("%-14s flags: %s  world fails: %s" % (name, r["bad"] or "NONE (control missed)", wf))


if __name__ == "__main__":
    main()
