"""Mirror test of the (2;1,4) row (own code). T'(x)=x/2, (3x-1)/2 on positives.
Mirror of Q(B): P(B)<->P(9B-1), B=10+144k under x->-x: B'=-B, 9B-1 -> 9B'+1, B'=134+144k.
Also the naive transcription B=10+144k vs 9B-1 under T'."""
CYC = {}
def fate(x):
    seen = []
    while x not in CYC:
        if x in seen:
            m = min(seen[seen.index(x):])
            for y in seen[seen.index(x):]: CYC[y] = m
            break
        seen.append(x)
        x = x // 2 if x % 2 == 0 else (3 * x - 1) // 2
    r = CYC[x]
    for y in seen: CYC[y] = r
    return r
def scan(label, base, f, kmax):
    first = None; cnt = 0; tot = 0; ex = []
    for k in range(kmax):
        B = base + 144 * k
        a, b = fate(B), fate(f(B)); tot += 1
        if a != b:
            cnt += 1
            if len(ex) < 6: ex.append((k, B, a, f(B), b))
    print(label, "fails", cnt, "of", tot, "first:", ex)
scan("mirror  B'=134+144k vs 9B'+1:", 134, lambda B: 9 * B + 1, 20000)
scan("naive   B =10+144k  vs 9B-1 :", 10, lambda B: 9 * B - 1, 20000)
print("cycle minima seen:", sorted(set(CYC.values())))
