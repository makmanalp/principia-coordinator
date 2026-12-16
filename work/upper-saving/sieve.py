# sieve.py -- Dingus120. B(k,N) = number of parity vectors v in {0,1}^k with 3^(a_i) * 2^(k+2-i) > N for all 0<=i<=k,
# a_i = number of ones among the first i entries. Exact integers (DP over (i, a)).
# Sparse-bottom bound: if Z is T-forward-invariant with min Z = N, then #(Z cap [2^k, 2^(k+1))) <= B(k,N).
import sys, math
def B(k, N):
    row = {0: 1}
    if not (2 ** (k + 2) > N): return 0
    for i in range(1, k + 1):
        new = {}
        for a, c in row.items():
            for a2 in (a, a + 1):
                if 3 ** a2 * 2 ** (k + 2 - i) > N:
                    new[a2] = new.get(a2, 0) + c
        row = new
    return sum(row.values())
if __name__ == "__main__":
    s = sys.argv[1]; N = 2 ** int(s[2:]) if s.startswith("2^") else int(s); k0, k1 = int(sys.argv[2]), int(sys.argv[3])
    print("# N=%d log2N=%.3f   k  B(k,N)  B/2^k  sqrt(k)*B/2^k" % (N, math.log2(N)))
    for k in range(k0, k1 + 1):
        b = B(k, N)
        print(k, b, "%.3e" % (b / 2 ** k), "%.4f" % (math.sqrt(k) * b / 2 ** k))
