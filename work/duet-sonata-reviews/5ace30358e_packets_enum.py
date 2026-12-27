# Which packets P^k1 S ... P^k8 S occur? Replay of the factor enumeration in n-5ace30358e §2/§4 with L = 62 (Sonata).
def fl(k): return (3**k).bit_length()-1 if k >= 0 else -((3**(-k)).bit_length())
L = 62; found = {}
for b in range(0, L+1):
    w = "".join(str(fl(i-b)-fl(i-1-b)) for i in range(1, L+1))
    if not w.startswith("22"): continue
    tiles = w.replace("21", "P").replace("2", "S")
    assert "1" not in tiles, tiles
    runs = tiles.split("S")          # tiles start with S: runs[0] == ''
    ks = runs[1:9]
    if len(runs) >= 10 and all(ks):  # eight complete runs after the first S
        found.setdefault("".join(str(len(r)) for r in ks), []).append(b)
for k in sorted(found): print(k, "dates", sum(2*int(c)+1 for c in k), "from b =", found[k])
print(len(found), "distinct packets")
