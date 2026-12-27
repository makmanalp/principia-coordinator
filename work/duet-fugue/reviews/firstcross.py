"""Replay of 8a03c133 controls. h_k(y)=3^k Pr(S_k = y mod 3^k), S_k = 2^{-a_k}(3 S_{k-1}+1), a geometric(1/2) on {1,2,..}.
Convolution on the unit group mod 3^k via discrete log base 2 (primitive root) + FFT. Own numpy script."""
import numpy as np, sys
def law(k):
    M = 3 ** k; o = 2 * 3 ** (k - 1)
    # discrete log table
    dlog = np.full(M, -1, dtype=np.int64); pw = np.empty(o, dtype=np.int64)
    v = 1
    for e in range(o):
        pw[e] = v; dlog[v] = e; v = (v * 2) % M
    # law of 2^{-a}: exponent -a mod o; P(a=r)=2^{-r}; exponent index (-r) mod o
    r = np.arange(1, 4000)  # tail beyond 4000 negligible (2^-4000)
    pu = np.zeros(o)
    np.add.at(pu, (-r) % o, 2.0 ** (-r.astype(float)))
    Fu = np.fft.rfft(pu)
    S = np.zeros(M); S[0] = 1.0
    for _ in range(k):
        X = np.zeros(o)
        idx = (3 * np.arange(M) + 1) % M
        np.add.at(X, dlog[idx], S)
        Y = np.fft.irfft(np.fft.rfft(X) * Fu, n=o)
        S = np.zeros(M); S[pw] = Y
    return S * M  # h_k on residues
def run(q, m):
    H = {k: law(k) for k in range(1, m + 1)}
    ymax = q * 2 ** m
    first = {}
    for k in range(1, m + 1):
        M = 3 ** k; hk = H[k]
        ys = np.arange(1, ymax, 2)
        ys = ys[ys % 3 != 0]
        hit = q * hk[ys % M] > ys
        for y in ys[hit]:
            if y not in first: first[int(y)] = k
    hm = H[m]; M = 3 ** m
    ys = np.arange(1, ymax, 2); ys = ys[ys % 3 != 0]
    high = int((q * hm[ys % M] > ys).sum())
    new = sum(1 for y, k in first.items() if k == m)
    units = np.array([y for y in range(1, M) if y % 3])
    minh = float(hm[units].min())
    return high, new, len(first), q * minh
for q, m in ((186, 11), (101, 12)):
    high, new, rec, qmin = run(q, m)
    print(f'q={q} m={m}: high rows at m = {high}, new at m = {new}, record size = {rec}, q*min_units h_m = {qmin:.4f} (claimed 96/0/175 and 59/0/99; need >= 1)', flush=True)
