import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from regime import run, X
from search import m_lt
from collections import Counter
random.seed(1)
states=set()
for k in range(6, 27):
    states |= set(run(k, lambda s: s not in (32, 34)))
caps=Counter(s for C,s in states)
print("cap distribution", sorted(caps.items()))
vals=[X - C//2 for C,s in states]
print("value range", min(vals), max(vals))
# representability density for random values with the same caps
hits=0; N=0
for C,s in states:
    for _ in range(20):
        v=random.randrange(1, X)
        N+=1
        if m_lt(v, s): hits+=1
print("random-value hit rate with survivor caps:", hits, "/", N)
