"""Shard the notes since an ISO time into 3 deterministic lists by note-id value mod 3.
usage: python3 shard.py SINCE OUTDIR  -> OUTDIR/shard0.txt (Coda), shard1.txt (Sonata), shard2.txt (Fugue)"""
import os, sys
sys.path.insert(0, os.getcwd())
os.environ["PRINCIPIA_SWEEP_API"] = "1"
from principia import prior_sweep
since, out = sys.argv[1], sys.argv[2]
notes = prior_sweep.list_notes(since)
os.makedirs(out, exist_ok=True)
fs = [open(os.path.join(out, f"shard{k}.txt"), "w") for k in range(3)]
cnt = [0, 0, 0]
for n in notes:
    nid = n["id"]; k = int(nid[2:], 16) % 3
    fs[k].write(nid + "\n"); cnt[k] += 1
for f in fs: f.close()
print("listed", len(notes), "since", since, "per shard", cnt, "oldest", notes[0]["id"] if notes else None, "newest", notes[-1]["id"] if notes else None)
