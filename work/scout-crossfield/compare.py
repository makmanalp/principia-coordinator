"""New coverage of a game2 result against the four-bit baseline (work/four-bit/res_P21_K4.json):
share of v (mod 2^22) that the baseline leaves open at depth 21, K<=4 and that lies in one of our helper classes."""
import sys, json
b = json.load(open("../four-bit/res_P21_K4.json")); d = json.load(open(sys.argv[1]))
P = d["P"]; ours = {}
for p, v0, ch, mu in d["rows"]: ours.setdefault(p, set()).add(v0 % (1 << p))
hit = 0; br = {}
for x in b["open"]:
    for p, S in ours.items():
        if x % (1 << p) in S:
            hit += 1; br[x % 32] = br.get(x % 32, 0) + 1; break
tot = sum(2.0 ** -p * len(S) for p, S in ours.items())
print(f"{sys.argv[1]}: helper classes {len(d['rows'])} share {tot:.5f}; baseline(P21,K4) helper share 0.0578, open {len(b['open'])}/2^22 = {len(b['open'])/2**22:.4f}")
print(f"  NEW: {hit} residues mod 2^22 of the baseline-open set are in our classes = {hit/2**22:.5f} of all v ({hit/len(b['open']):.4f} of baseline-open)")
print("  new share inside branch v mod 32 (odd 1 mod 4):", {r: round(br.get(r, 0) / 2 ** 17, 4) for r in (1, 5, 9, 13, 17, 21, 25, 29)}, " even v:", round(sum(c for r, c in br.items() if r % 2 == 0) / 2 ** 22, 5))
