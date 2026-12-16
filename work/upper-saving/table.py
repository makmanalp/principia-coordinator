# table.py -- Dingus120. Summary table from out/oct_<u>.txt and out/info.txt.
import math
info = {}
for line in open("out/info.txt"):
    d = dict(p.split("=") for p in line.replace("future>=nstar:", "fut=").replace("dens(Z_u)<2^24", "dens").replace("J/log2", "r").replace("log2(nstar)", "l2").split() if "=" in p)
    info[int(d["u"])] = d
print("u | N' | J | J/log2 N' | k | delta_k | D10/2^k | D01/2^k | D10/(2^k d(1-d)) | D10-/S | D01-/S | (D10-/S)/(d(1-d))")
for u in (5, 46, 1256, 58810, 1239478):
    for line in open("out/oct_%d.txt" % u):
        if line[0] == "#": continue
        f = line.split(); k = int(f[0])
        if k not in (20, 23, 26): continue
        zo, zX, zY, d10, d01, S, s10, s01 = map(int, f[1:9]); n = 2 ** k
        d = zo / n; q = d * (1 - d)
        print("%d | %s | %s | %s | %d | %.3g | %.3g | %.3g | %.3f | %.3g | %.3g | %.3f" % (u, info[u]["nstar"], info[u]["J"], info[u]["r"], k, d, d10 / n, d01 / n, d10 / n / q, s10 / S, s01 / S, s10 / S / q))
