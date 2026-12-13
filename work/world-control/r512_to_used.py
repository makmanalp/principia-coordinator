#!/usr/bin/env python3 -I
"""derived data: r512 helpers.tsv (i j d tag arg1 arg2 a s) -> 'a<TAB>s<TAB>tag:arg1:arg2' for world_reclose.py; leaves unchanged."""
import sys
for line in open(sys.argv[1]):
    if line.startswith("#"):
        continue
    w = line.rstrip("\n").split("\t")
    print("%s\t%s\t%s:%s:%s" % (w[6], w[7], w[3], w[4], w[5]))
