import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "p415-orders"))
from check import data, construct
from index import index_E, formula
from fractions import Fraction
for K in (8, 9):
    x0, es, L, AK = construct(K)
    _, _, a, As = data(x0, K)
    V, Np, g = formula(a, As)
    print(K, "elim deg K:", Fraction(index_E(a, As, K), V*Np), "deg K+1:", Fraction(index_E(a, As, K+1), V*Np), "g", g, flush=True)
