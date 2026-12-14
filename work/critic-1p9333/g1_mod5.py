# Independent check of the mod-5 control constant in anton's "Half of the angular variance" (section 11):
# label 1_{5|n}, pairs (Q(v), Q(v+w)) for a root w of E8; ratio P(differ) / (2 rho (1-rho)) over v in E8/5E8.
from fractions import Fraction as F
from itertools import product
# E8 Cartan matrix (Bourbaki), Gram of simple roots; Q(v) = v^T G v / 2
G = [[0]*8 for _ in range(8)]
for i in range(8): G[i][i] = 2
for a, b in ((0,2),(2,3),(3,4),(4,5),(5,6),(6,7),(1,3)): G[a][b] = G[b][a] = -1
def Q(v): return sum(v[i]*v[i] for i in range(8)) + sum(G[i][j]*v[i]*v[j] for i in range(8) for j in range(i+1, 8))
n0 = both = tot = 0
for v in product(range(5), repeat=8):
    q = Q(v) % 5
    w = list(v); w[0] += 1
    q2 = Q(w) % 5
    tot += 1; n0 += (q == 0); both += (q == 0 and q2 == 0)
rho = F(n0, tot); pb = F(both, tot)
print("N(Q=0) =", n0, " rho =", rho, " both =", both)
print("ratio P(differ)/(2rho(1-rho)) =", (rho - pb)/(rho*(1-rho)), "=", float((rho - pb)/(rho*(1-rho))))
