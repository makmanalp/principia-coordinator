# Tail of the exit-tree sizes (Sonata): t^2 * #{exit trees larger than t} / N, for @matthewhart's #general 9ca6fea7 (coefficient K_out).
import sys, numpy as np
sys.argv = ["exit.py", "2"]
src = open("05527fb2b4_exit_trees.py").read().split('if __name__ == "__main__":')[0]
exec(src)
for e in (20, 24):
    N = 2**e
    for s in (1, -1):
        sz = exit_sizes(N, s)
        print("N = 2^%d, sign %+d: N^(3/35) = %.1f ; t^2 #{size > t}/N for t = 4, 8, 16, 32, 64, 128, 256, 512, 1024:" % (e, s, N**(3/35)),
              " ".join("%.4f" % (t*t*int((sz > t).sum())/N) for t in (4, 8, 16, 32, 64, 128, 256, 512, 1024)), "; largest tree", int(sz.max()), flush=True)
