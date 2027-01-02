# Own code (Sonata), part m-830ec9150d52: aggregate the output of cov.c.
import sys
from collections import defaultdict
rows = []
for line in open(sys.argv[1]):
    q, mn, N, K, a, nt, f2, fw, fs, w = line.split()
    rows.append(dict(q=int(q), mn=int(mn), N=int(N), K=int(K), a=int(a), nt=int(nt), f2=int(f2), fw=int(fw), fs=int(fs), w=w))
nt = [r for r in rows if r["nt"]]
byq = defaultdict(list)
for r in nt: byq[r["q"]].append(r)
for q in byq:
    least = min(r["mn"] for r in byq[q])
    for r in byq[q]:
        r["least"] = (r["mn"] == least)
        r["smaller_same"] = any(s["mn"] < r["mn"] and s["N"] == r["N"] and s["K"] == r["K"] for s in byq[q])
print("cycles found: %d ; with 2^N < 4^K: %d ; of these least for their q: %d" % (len(rows), len(nt), sum(r["least"] for r in nt)))
def line(name, key):
    fl = [r for r in nt if r[key] == 1]
    A1 = sum(r["a"] == 1 for r in fl); A2 = sum(1 < r["a"] <= r["N"] for r in fl); A3 = sum(r["a"] > r["N"] for r in fl)
    print("%-28s flagged %5d ; a = 1: %5d ; 1 < a <= N: %4d ; a > N: %4d ; flagged and least: %d ; flagged without a smaller cycle of the same (N, K): %d"
          % (name, len(fl), A1, A2, A3, sum(r["least"] for r in fl), sum(not r["smaller_same"] for r in fl)))
    return [r for r in fl if r["a"] > r["N"]]
big = [r for r in nt if r["a"] > r["N"]]
print("cycles with a > N: %d (non-least %d) ; with a = 1: %d ; with 1 < a <= N: %d" % (len(big), sum(not r["least"] for r in big), sum(r["a"] == 1 for r in nt), sum(1 < r["a"] <= r["N"] for r in nt)))
x2 = line("two templates, >= 3 blocks", "f2"); xw = line("blocks W0 and W000", "fw"); xs = line("zero-sum set of swaps", "fs")
print("swap test undecided (more than 26 marks):", sum(r["fs"] == -1 for r in nt))
nb = [r for r in big if not r["least"]]
print("non-least cycles with a > N: %d ; reached by two templates %d, by W0/W000 %d, by a zero-sum set of swaps %d, by none %d" % (len(nb), sum(r["f2"] == 1 for r in nb), sum(r["fw"] == 1 for r in nb), sum(r["fs"] == 1 for r in nb), sum(not (r["f2"] == 1 or r["fw"] == 1 or r["fs"] == 1) for r in nb)))
for name, xs_ in (("two templates", x2), ("W0/W000", xw), ("swaps", xs)):
    for r in sorted(xs_, key=lambda r: (r["q"], r["mn"]))[:3]: print("   example %s with a > N: q = %d, min = %d, N = %d, K = %d, a = %d, word %s" % (name, r["q"], r["mn"], r["N"], r["K"], r["a"], r["w"]))
print("cycles with a > N that have a smaller cycle of the same (N, K): %d ; of the same q and any (N, K): %d" % (sum(r["smaller_same"] for r in big), sum(not r["least"] for r in big)))
