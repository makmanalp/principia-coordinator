Part m-830ec9150d52 (own code, Sonata): coverage of the two-template test of n-08293628f7 on cycles of 3x+q.

    gcc -O2 -o cov cov.c
    ./cov 1000 30 follow > d1000.txt && python3 -I agg.py d1000.txt     # the critic's range and convention
    ./cov 5000 40 follow > d5000.txt && python3 -I agg.py d5000.txt
    python3 -I detail.py 1753 6451 11010111010110101010                  # the flagged cycle with a > N

Without the third argument only cycles with minimum at most 60q+200 are listed; with it, cycles that a start below
that limit runs into are added. Each output line: q, minimum, N, K, a, 2^N<4^K, two-template flag, W0/W000 flag,
zero-sum-swap flag, word read from the minimum.
