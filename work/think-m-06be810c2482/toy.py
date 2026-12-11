# Toy wallet: T'(n)=n/2 (even), n+3 (odd; upward like 3n+1); S'={3}, gate 3--26 (=9*3-1), price 3, K=196609.
K=196609
def T(n): return n//2 if n%2==0 else n+3
def sink(n):
    while n not in (1,2,3): n=T(n)
    return 1 if n in (1,2) else 3
assert sink(26)==1 and sink(3)==3
N=10**6
assert all(sink(n) in (1,3) for n in range(1,N))
# BandReturnBound hypothesis needs a gate priced >= K*m with m>=1: impossible since price 3 < K.
assert 3 < K*1
print("ok: 3 and 26 in different T'-components; no gate ever in a band [K m, 2K m)")
