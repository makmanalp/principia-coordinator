"""Census of Row314CompFiveGraph.book terminals meeting a target ray.

Own reimplementation of the Lean definitions (Row314EnvelopePacked.materialize,
Row314AffineTerminals.Terminal, Row314GraphModularAvoid.pull), stdlib only.
Usage: python3 -I census.py <src dir> <r0> <M>
"""
import re, sys, json
from math import gcd
from pathlib import Path

src = Path(sys.argv[1])
R0, M = int(sys.argv[2]), int(sys.argv[3])

# ---- headers
header = {}
hre = re.compile(r'def h(\d+) \(i : ℕ\) : Option Claim := \(#\[(.*?)\] : Array Claim\)', re.S)
cre = re.compile(r'⟨⟨(\d+),(\d+)⟩,(\d+)⟩')
for k in range(5):
    for m in hre.finditer((src / f'Headers{k}.lean').read_text()):
        blk = int(m.group(1))
        for j, c in enumerate(cre.finditer(m.group(2))):
            header[32 * blk + j] = ((int(c.group(1)), int(c.group(2))), int(c.group(3)))
assert len(header) == 4865, len(header)


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def endpoint(f, j):
    a, d = f
    x, odd = a, 0
    for _ in range(j):
        if x % 2:
            odd += 1
        x = T(x)
    return (x, 3 ** odd * (d // 2 ** j))


def upper(f):
    return (9 * f[0] - 1, 9 * f[1])


def inverse(k, bits, f):
    while k > 0:
        if bits % 2 == 0:
            f = (2 * f[0], 2 * f[1])
        else:
            f = ((2 * f[0] - 1) // 3, (2 * f[1]) // 3)
        bits //= 2
        k -= 1
    return f


def decode(base, v, words):
    out = []
    for w in words:
        bits, tag = w // base, w % base
        j = bits.bit_length() - 1 if bits > 0 else 0  # Nat.log2 0 = 0
        s = inverse(j, bits, v)
        back = tag % 2 == 1
        form = ((s[0] + 1) // 9, s[1] // 9) if back else s
        prior = None if tag // 2 == 0 else tag // 2 - 1
        out.append((form, j, back, prior))
        v = endpoint(form if back else upper(form), j)  # Gate.exit
    return out

# ---- packets
nodes = {}
pre = re.compile(r'def raw(\d+) : List Packet := \[(.*?)\]\n\ndef chunk\1 : List Node := materialize header (\d+) raw\1', re.S)
kre = re.compile(r'⟨(\d+),\[([\d,]*)\],\[([\d,]*)\]⟩')
for k in range(14):
    for m in pre.finditer((src / f'Packets{k}.lean').read_text()):
        start = int(m.group(3))
        for off, p in enumerate(kre.finditer(m.group(2))):
            i = start + off
            clock = int(p.group(1))
            deps = [int(x) for x in p.group(2).split(',') if x]
            words = [int(x) for x in p.group(3).split(',') if x]
            n = header.get(i, ((0, 0), 0))
            es = decode(2 * (len(deps) + 1), endpoint(n[0], clock), words)
            nodes[i] = (n, clock, deps, es)
assert sorted(nodes) == list(range(4865)), (len(nodes), min(nodes), max(nodes))


def pull(a, d, ray):
    """All u with a+d*u = r (mod m): None or (u0, m/gcd(m,d))."""
    r, m = ray
    g = gcd(m, d)
    if (r - a) % g:
        return None
    mm = m // g
    if mm == 1:
        return (0, 1)
    u0 = ((r - a) // g) * pow(d // g, -1, mm) % mm
    assert (a + d * u0 - r) % m == 0
    return (u0, mm)


def reduce_rays(rays):
    rays = sorted(set(rays), key=lambda x: x[1])
    out = []
    for r, m in rays:
        if any(m % m2 == 0 and r % m2 == r2 for r2, m2 in out):
            continue
        out.append((r, m))
    return out

target = (R0 % M, M)
bad = {}
for i in range(4865):
    n, clock, deps, es = nodes[i]
    claims = [header[j] for j in deps if j in header]
    rays = []
    for form, j, back, prior in es:
        if prior is None:
            p = pull(form[0], form[1], target)
            if p:
                rays.append(p)
        else:
            d = claims[prior]
            off = (form[0] - d[0][0]) // d[0][1]
            st = form[1] // d[0][1]
            assert d[0][0] + d[0][1] * off == form[0] and d[0][1] * st == form[1]
            for jj in deps:
                if header.get(jj) == d:
                    for ray in bad[jj]:
                        p = pull(off, st, ray)
                        if p:
                            rays.append(p)
    bad[i] = reduce_rays(rays)

hit = {i: b for i, b in bad.items() if b}
print('nodes with bad classes', len(hit), 'total rays', sum(map(len, hit.values())))
owners = []
for i, b in sorted(hit.items()):
    (a, d), fee = header[i]
    for u0, m in b:
        owners.append(dict(i=i, ray=(u0, m), owner=(a + d * u0, d * m)))
print('largest lists', sorted(((len(b), i) for i, b in hit.items()), reverse=True)[:10])
json.dump(dict(target=target, bad={str(k): v for k, v in hit.items()}, owners=owners),
          open(sys.argv[4] if len(sys.argv) > 4 else 'census.json', 'w'))
for o in owners[:40]:
    print(o)
