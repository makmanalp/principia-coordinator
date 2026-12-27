# Replay of the return-word enumeration in n-f85e1325ac §3 (own code, Sonata). Exact integer floors of k*log2(3).
def fl(k):  # floor(k*log2 3), k integer: bit_length(3^k)-1 for k>=0 ; -(bit_length(3^|k|)) for k<0
    return (3**k).bit_length()-1 if k >= 0 else -((3**(-k)).bit_length())
marker = "2212121221212212122"
C = "221212122121"; A = "22121"
res = {}
for t in range(0, 101):
    w = "".join(str(fl(j-t)-fl(j-1-t)) for j in range(1, 101))
    offs = [i for i in range(len(w)-len(marker)+1) if w.startswith(marker, i)]
    res[t] = (w, offs)
print("digits used:", sorted(set("".join(w for w, _ in res.values()))))
print("max first marker offset:", max(o[0] for _, o in res.values()), " words without marker:", sum(1 for _, o in res.values() if not o))
start0 = [t for t, (_, o) in res.items() if o and o[0] == 0]
print("t with marker at offset 0:", start0)
for t in start0:
    w, o = res[t]; nxt = o[1]; seg = w[:nxt]
    # parse seg into C and A greedily (C first)
    out = []; i = 0
    while i < len(seg):
        if seg.startswith(C, i): out.append("C"); i += 12
        elif seg.startswith(A, i): out.append("A"); i += 5
        else: out.append("?"); break
    print("t=%d next marker offset %d, return word %s" % (t, nxt, "".join(out)))
# all gaps between consecutive markers over all words
gaps = sorted({b-a for _, o in res.values() for a, b in zip(o, o[1:])})
print("all gaps between consecutive markers:", gaps)
# no AA: check tiling of every word from its first marker
