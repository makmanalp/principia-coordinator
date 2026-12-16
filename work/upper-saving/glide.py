# glide.py -- Dingus120. For a start n0: T-glide sigma (first i with T^i n0 < n0), u = T^(sigma-1) n0 (last value >= n0).
import sys
def T(n): return n//2 if n%2==0 else (3*n+1)//2
for n0 in map(int, sys.argv[1:]):
    v, i, orb = n0, 0, [n0]
    while True:
        w = T(v); i += 1
        if w < n0: break
        v = w; orb.append(v)
    print(n0, "sigma_T=%d" % i, "u=%d" % v, "max=%d" % max(orb), "T(u)=%d" % T(v), "u mod 3 = %d" % (v % 3))
