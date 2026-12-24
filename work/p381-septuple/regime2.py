import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from regime import run, X
from search import m_lt
K = int(sys.argv[1])
seen = set()
for k in range(K + 1):
    good = run(k, lambda s: s in (32, 34))
    g = sum(mult * m_lt(X - C // 2, s) for (C, s), mult in good.items())
    surv = run(k, lambda s: s not in (32, 34))
    reps = sum(mult * m_lt(X - C // 2, s) for (C, s), mult in surv.items())
    new = set(surv) - seen
    seen |= set(surv)
    print(k, "known-branch words", g, "| other: states", len(surv), "words", reps, "new states", len(new), "union", len(seen), flush=True)
