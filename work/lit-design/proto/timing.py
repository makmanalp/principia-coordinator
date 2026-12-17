import sys, time
sys.path.insert(0, sys.argv[1])
from principia import unified
ix = unified.Index(sys.argv[2])
qs = ["Krasikov Lagarias bounds for the 3x+1 problem using difference inequalities",
      "The first k parities of the orbit of n depend only on n mod 2^k, and every parity vector occurs",
      "Collatz conjecture every orbit reaches one", "stopping time"]
for q in qs:
    terms = unified.terms_of(q)[:16]
    T = {}
    t = time.time(); ix.rec_scores(terms, {}, 300); T["rec"] = time.time() - t
    t = time.time(); ix.rec_scores(terms, {}, 300, hq=True); T["hq"] = time.time() - t
    t = time.time(); rare = sorted(terms, key=ix.idf)[:6] if len(terms) > 6 else terms; T["idf"] = time.time() - t
    t = time.time(); ix.body_scores(rare, {}, 900); T["body"] = time.time() - t
    t = time.time(); ix.phrase_rows(terms, {}); T["phrase"] = time.time() - t
    t = time.time(); ix.search(q, 10); T["total"] = time.time() - t
    print(f"{len(terms):2d} terms " + " ".join(f"{k}={v*1000:.0f}ms" for k, v in T.items()) + f"  {q[:50]}")
