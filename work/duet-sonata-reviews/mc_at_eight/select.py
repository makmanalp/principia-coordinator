# Own state selection for the backward comparison (forward mass pass with a threshold), after n-5f52419557 §4.
import sys, time, pickle
sys.path.insert(0, '.')
import engine as E
thr = 2.0**(-int(sys.argv[1])) if len(sys.argv) > 1 else 2.0**-16
seq = [53, 53, 41, 53, 53, 53, 53, 53, 53, 41, 53, 53]
mass = {}
seeds = set()
for c0 in (0, 1):
    for c1 in (0, 1):
        for c2 in (0, 1):
            for c3 in (0, 1):
                z = E.canon(tuple((c0 + c1*i1 + c2*i2 + c3*i3) % 2 for (i1, i2, i3) in E.VERT))[0]
                mass[z] = mass.get(z, 0.0) + 1/16; seeds.add(z)
S = {n: [set() for _ in E.RET[n]] for n in (53, 41)}
encountered = set(seeds)
t0 = time.time(); maxkept = 0
for ri, n in enumerate(seq):
    for p, (kind, row) in enumerate(E.RET[n]):
        kept = {z: m for z, m in mass.items() if m >= thr or z in E.SPECIAL}
        for z in E.SPECIAL: kept.setdefault(z, 0.0)
        for z, m in mass.items():
            if z in kept: continue
            cnt = [0, 0, 0]
            for k in range(4): cnt[(z[k] % 2) + (z[k+4] % 2)] += 1
            kept[E.Z0] += m*cnt[0]/4; kept[E.Z10] += m*cnt[1]/4; kept[E.Z1] += m*cnt[2]/4
        if ri >= 3: S[n][p] |= set(kept)
        encountered |= set(kept); maxkept = max(maxkept, len(kept))
        new = {}
        for z, m in kept.items():
            if m == 0.0: continue
            for y in E.children(z, kind)[3]:
                zc = E.canon(y)[0]; new[zc] = new.get(zc, 0.0) + m
        tot = sum(new.values()); mass = {z: m/tot for z, m in new.items()}
        encountered |= set(mass)
    print("return %d (%d): states with mass %d, kept (last) %d, encountered %d, %.0fs" % (ri, n, len(mass), len(kept), len(encountered), time.time() - t0), flush=True)
cop = set()
for z in encountered:
    for c in E.copies(z): cop.add(E.canon(c)[0])
print("face copies of encountered states:", len(cop))
shared0 = S[53][0] | S[41][0] | seeds
layers = {53: [], 41: []}
for n in (53, 41):
    for p in range(len(E.RET[n])):
        base = set(shared0) if p == 0 else (S[53][p] | S[41][p] if p <= 21 else set(S[n][p]))
        layers[n].append(sorted(base | set(E.SPECIAL) | cop))
init = layers[53][0]; assert layers[41][0] == init
trans = sum(len(E.children(z, E.RET[n][p][0])[3]) for n in (53, 41) for p in range(len(E.RET[n])) for z in layers[n][p])
print("threshold 2^-%s: initial states %d, largest layer %d, transitions by position %d (reference in the note: 1436, 1956, 2818218)" % (sys.argv[1] if len(sys.argv) > 1 else "16", len(init), max(len(l) for n in (53, 41) for l in layers[n]), trans))
pickle.dump(layers, open("layers_%s.pkl" % (sys.argv[1] if len(sys.argv) > 1 else "16"), "wb"))
