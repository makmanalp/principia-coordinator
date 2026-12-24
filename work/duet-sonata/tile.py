# Tile test (own code, Sonata).
# Y = sum_j 3^(j-1) 2^(-S_j) in R and X = the same series in Z_3, gaps a_j ~ Geom(1/2).
# g = density of Y solves g(y) = (1/3) sum_{a>=1, 2^a y > 1} g((2^a y - 1)/3).
# h_k(y, r mod 3^k) = 3^k * (density of Y on {X = r mod 3^k}) satisfies
#   h_k(y, r) = sum_{a : 2^a r = 1 mod 3} h_{k-1}((2^a y - 1)/3, (2^a r - 1)/3 mod 3^(k-1)),  h_0 = g.
# If the joint law is uniform on a tile Omega (density c on Omega, 0 off it), then h_k(Y, X) -> c along nu-samples.
import math, random, sys, pickle
YMAX = 64.0; H = 1.0/256; NG = int(YMAX/H) + 1
def interp(g, z):
    if z >= YMAX: return g[-1]*(YMAX/z)**2
    t = z/H; i = int(t); f = t - i
    return g[i]*(1-f) + g[i+1]*f if i+1 < NG else g[i]
def solve_g(iters=120):
    g = [1.0 if i*H <= 1 else 0.0 for i in range(NG)]
    for it in range(iters):
        new = [0.0]*NG
        for i in range(1, NG):
            y = i*H; s = 0.0; p = 2.0
            while True:
                z = (p*y - 1)/3
                if z > 0:
                    v = interp(g, z); s += v
                    if z > 8*YMAX: 
                        s += v/3.0   # rest of the geometric tail: factor 1/4 per further a
                        break
                p *= 2
            new[i] = s/3
        new[0] = new[1]
        mass = sum(new)*H + new[-1]*YMAX      # tail mass of g(64)(64/z)^2 beyond 64
        g = [v/mass for v in new]
    return g
if __name__ == "__main__":
    g = solve_g(int(sys.argv[1]) if len(sys.argv) > 1 else 120)
    pickle.dump(g, open("g.pkl", "wb"))
    mx = max(g); im = g.index(mx)
    print("max g = %.4f at y = %.3f ; g(0+) = %.4f ; g(64)*64^2 = %.3f (tail constant)" % (mx, im*H, g[1], g[-1]*YMAX**2))
    for y in (0.05, 0.1, 0.2, 0.33, 0.5, 0.75, 1, 1.5, 2, 3, 5, 10, 20):
        print("  g(%5.2f) = %.4f" % (y, interp(g, y)))
