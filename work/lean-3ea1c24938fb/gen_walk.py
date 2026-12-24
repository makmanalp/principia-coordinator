"""Write the walk chunk files TwoLevelKLambda5Walk<k>.lean from cert_21200.json.

Usage: gen_walk.py <steps per theorem (multiple of 10000)> <theorems per file> [outdir]
Chunk j proves walkTo <state j+1> F <state j> = true; the last chunk's target is (0,0,0,0,0) (it ends by H < cur).
"""
import json
import sys

sys.set_int_max_str_digits(0)
per_thm = int(sys.argv[1])
per_file = int(sys.argv[2])
outdir = sys.argv[3] if len(sys.argv) > 3 else "out"
c = json.load(open("cert_21200.json"))
states = [tuple(int(x) for x in st) for st in c["states"]]
stride = per_thm // 10000
picks = states[::stride]
if picks[-1] != states[-1]:
    picks.append(states[-1])
# chunk j: from picks[j] to picks[j+1]; the last pick is the final state (H < cur), its chunk is the one ending there
chunks = []
for j in range(len(picks) - 1):
    st, tg = picks[j], picks[j + 1]
    last = j == len(picks) - 2
    fuel = tg[0] - st[0] + (1 if last else 0)
    tgt = (0, 0, 0, 0, 0) if last else tg[1:]
    chunks.append((j, fuel, st[1:], tgt))
NS = "CollatzConjecture.TwoLevelKLambda5"
files = [chunks[i:i + per_file] for i in range(0, len(chunks), per_file)]
for fi, group in enumerate(files, 1):
    out = [f"import Collatz.Community.Ledger.TwoLevelKLambda5Base", "",
           f"/-! Walk chunks {group[0][0]}..{group[-1][0]} of `TwoLevelKLambda5` (kernel-checked; part lean-3ea1c24938fb). -/",
           "", f"namespace {NS}", ""]
    for j, fuel, st, tgt in group:
        out += ["set_option maxRecDepth 100000 in", "set_option maxHeartbeats 0 in",
                f"theorem walk_c{j} : walkTo {' '.join(map(str, tgt))} {fuel} {' '.join(map(str, st))} = true := by",
                "  decide +kernel", ""]
    out += [f"end {NS}", ""]
    open(f"{outdir}/TwoLevelKLambda5Walk{fi}.lean", "w").write("\n".join(out))
print("chunks", len(chunks), "files", len(files))
