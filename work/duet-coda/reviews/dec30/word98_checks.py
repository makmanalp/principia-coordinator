import math
NP = 60000                                   # pairs
extra = set(4*q*q+3 for q in range(1, 200))
b = [1 if (j % 4 == 1 or j in extra) else 2 for j in range(NP)]   # 1 = A(12), 2 = B(21)
gaps = []
for x in b: gaps += ([1, 2] if x == 1 else [2, 1])
gaps = gaps[1:]                               # drop the first gap of the initial B
t = [0]
for g in gaps: t.append(t[-1] + g)
# (a) 2^{t_i} <= 3^i  <=>  t_i <= i*log2(3)  (exact via integers for moderate i, float margin elsewhere)
L = math.log2(3)
bad_a = [i for i in range(len(t)) if t[i] > i * L + 1e-9]
print("(a) dates checked", len(t), " violations of 2^t_i <= 3^i:", len(bad_a), bad_a[:5])
# (b) two-window rule on a late stretch: D_i(U)=a or D_i(V)=b at every date in [I0, I1), and e_i < e_{i+U} + e_{i+V}
D = lambda i, s: t[i+s] - t[i]
I0, I1 = 40000, 100000
found = []
for U in range(1, 41):
    for V in range(U+1, 41):
        # candidate a: values of D(U) ; b: values of D(V); need cover of all i
        DU = [D(i, U) for i in range(I0, I1)]; DV = [D(i, V) for i in range(I0, I1)]
        for a in set(DU):
            rest = [DV[k] for k in range(len(DU)) if DU[k] != a]
            if rest and len(set(rest)) == 1:
                bb = rest[0]
                if all(gaps[i] < gaps[i+U] + gaps[i+V] for i in range(I0, I1)):
                    found.append((U, V, a, bb))
            elif not rest:
                if all(gaps[i] < gaps[i+U] + gaps[i+V] for i in range(I0, I1)):
                    found.append((U, V, a, None))
print("(b) two-window rules on dates [%d,%d) with U<V<=40:" % (I0, I1), found[:5], "count", len(found))
# (c) first floor(n^2/10000)+1 length-n factors distinct
s = ''.join(map(str, gaps))
fails = []
for n in range(100, 3001, 100):
    k = n * n // 10000 + 1
    f = [s[i:i+n] for i in range(k)]
    if len(set(f)) != k: fails.append(n)
print("(c) n in 100..3000 step 100, distinctness failures:", fails)
