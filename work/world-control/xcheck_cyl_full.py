#!/usr/bin/env python3 -I
"""Cross-check our per-cylinder counts (world_replay_full.py JSONL) against the shipped cylinders.tsv (Pandoro63).
usage: xcheck_cyl_full.py CYLINDERS.tsv OUT.jsonl [OUT2.jsonl ...]   (duplicates by cylinder: first record kept)"""
import json
import sys


def main():
    ship = {}
    for line in open(sys.argv[1]):
        w = line.rstrip("\n").split("\t")
        if w[0] == "cyl":
            continue
        ship[w[0]] = dict(leaves=int(w[1]), maxdepth=int(w[2]), helpers=int(w[3]), labels=int(w[4]), components=int(w[5]))
    ours = {}
    for fn in sys.argv[2:]:
        for line in open(fn):
            r = json.loads(line)
            ours.setdefault(r["cyl"], r)
    miss = sorted(set(ship) - set(ours))
    extra = sorted(set(ours) - set(ship))
    diff = []
    for c in sorted(set(ship) & set(ours)):
        for k, v in ship[c].items():
            if ours[c].get(k) != v:
                diff.append((c, k, v, ours[c].get(k)))
    print("cylinders shipped %d, ours %d, missing %s, extra %s, count mismatches %d %s"
          % (len(ship), len(ours), miss[:5], extra[:5], len(diff), diff[:5]))


if __name__ == "__main__":
    main()
