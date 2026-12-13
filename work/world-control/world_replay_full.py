#!/usr/bin/env python3 -I
"""Full world control on DreamingOfClouds' combined witness packages (Pandoro63, own code, stdlib; data read only).

Reads either
  * a combined stage dir (oddu-bprime/witness/{ou,ou2,ou3} at commit fb28ee3): helpers.tsv.gz (col 1 = cylinder r/a),
    labels.txt.gz and witness.txt.gz (sections "#CYL r/a"), leaves.txt.gz (col 1 = cylinder), cylinders.tsv; or
  * a single r512-format package (--single; e.g. k24-gate-ray/whole_ray): helpers/labels/leaves/witness, one "cylinder" 0/0.
Formats as in r512-forests/README.md and oddu-bprime/README.md section "Witness replay files" (read as text, no foreign code).

Per cylinder r/a (sub-ray t = r mod 2^a of B(t) = A + S t):
 (S1) helper rows: s = 2^i 3^j and a = d + floor(s A / S);
 (S2) labels: both root arms and both arms of every helper are labels (forced-step normal form keyT); our helper-graph
      components reproduce the shipped comp column up to renaming;
 (S3) leaves: every leaf meets the cylinder, no leaf is a prefix of another, clipped Kraft sum = 2^-a (exact partition;
      leaves with depth < a are clipped to the cylinder, as the README says for 210 OU2 leaves);
 (S4) witness leaves = leaf file (same order); every chain is connected (hops joined by helper-graph paths from arm 9B-1
      to arm B);
 (SYM) EVERY leaf, EVERY hop "C u v t": the D-step class identity, i.e. the affine forms in w of labels u, v on the leaf
      class t = res + 2^D w agree after t steps (t <= D so every parity is forced).  This is an identity of affine maps,
      so it holds at every 2-adic point of the leaf, in every world at once.
 (W) world control, stratified: in each world d (T_d(n) = n/2 or (3n+d)/2, world integers d*f(j/d)) N_d points per
      cylinder, j = j0 + 2^a m (j0 = d r mod 2^a, m = 0,1,..., j divisible by d skipped): exact-integer replay of root
      arms, hops and the helper arms on the chain, then Q at the buyer and at every chain helper, price inequality
      0 < f(t) < 2^E B(t) at the false helpers.  Same metrics as world_replay.py (n-9e4d13bff4).

usage: world_replay_full.py SRC OUT.jsonl [--single] [--worlds 1:4,7:4,-1:12,5:12,11:8,13:8,17:8] [--E 30]
                            [--shard K/N] [--only r/a,...] [--skip DONE.jsonl] [--nosym]
"""
import gzip
import json
import sys
import time
from collections import Counter, deque
from fractions import Fraction

LIM = 1 << 20


def v2(n):
    return (n & -n).bit_length() - 1


def make_world(d):
    def step(n):
        return (3 * n + d) >> 1 if n & 1 else n >> 1
    memo = {}

    def label(n):
        path, seen, x = [], {}, n
        for _ in range(10 ** 6):
            if x in memo:
                lab = memo[x]
                break
            if x in seen:
                lab = min(path[seen[x]:], key=abs)
                break
            seen[x] = len(path)
            path.append(x)
            x = step(x)
        else:
            return None
        for y in path:
            if abs(y) < LIM:
                memo[y] = lab
        return lab
    return step, label


def keyT(X, Y):
    a, s = X, Y
    while s % 2 == 0:
        if a & 1:
            a, s = (3 * a + 1) // 2, 3 * s // 2
        else:
            a, s = a // 2, s // 2
    k = 0
    while s % 3 == 0:
        s //= 3
        k += 1
    assert s == 1, "slope not 2^i 3^j"
    return a, k


def opn(fn):
    return gzip.open(fn, "rt") if fn.endswith(".gz") else open(fn)


def parse_AS(line, A, S):
    for w in line.replace(";", " ").replace(",", " ").split():
        if w[:2] in ("A=", "S="):
            num = ""
            for ch in w[2:]:
                if not (ch.isdigit() or (ch == "-" and not num)):
                    break
                num += ch
            if w[0] == "A":
                A = int(num)
            else:
                S = int(num)
    return A, S


# ---------- streaming readers: yield (cyl, payload) in file order ----------

def gen_helpers(fn, single, hdr):
    cur, buf = None, []
    for line in opn(fn):
        if line.startswith("#"):
            hdr["A"], hdr["S"] = parse_AS(line, hdr.get("A"), hdr.get("S"))
            continue
        w = line.rstrip("\n").split("\t")
        if single:
            c = "0/0"
        else:
            c, w = w[0], w[1:]
        if c != cur:
            if cur is not None:
                yield cur, buf
            cur, buf = c, []
        buf.append((int(w[0]), int(w[1]), int(w[2]), w[3], w[4], w[5], int(w[6]), int(w[7])))
    if cur is not None:
        yield cur, buf


def gen_sections(fn, single, kind):
    """labels: (nl, nc, [(a,k,c)]);  witness: [((res,D), [(u,v,t,ca,cb)])]"""
    cur = "0/0" if single else None
    buf = []
    for line in opn(fn):
        if line.startswith("#CYL"):
            if cur is not None:
                yield cur, buf
            cur, buf = line.split()[1], []
            continue
        if line.startswith("#") or not line.strip():
            continue
        w = line.split()
        if kind == "labels":
            buf.append(tuple(int(x) for x in w))
        else:
            if w[0] == "L":
                buf.append(((int(w[1]), int(w[2])), []))
            elif w[0] == "C":
                buf[-1][1].append(tuple(int(x) for x in w[1:6]))
    if cur is not None:
        yield cur, buf


def gen_leaves(fn, single):
    cur, buf = None, []
    for line in opn(fn):
        if line.startswith("#") or not line.strip():
            continue
        w = line.split()
        if single:
            c = "0/0"
        else:
            c, w = w[0], w[1:]
        if c != cur:
            if cur is not None:
                yield cur, buf
            cur, buf = c, []
        buf.append((int(w[0]), int(w[1])))
    if cur is not None:
        yield cur, buf


# ---------- per-cylinder work ----------

def path(adj, u, v):
    if u == v:
        return []
    prev = {u: None}
    q = deque([u])
    while q:
        x = q.popleft()
        if x == v:
            break
        for y, h in adj.get(x, []):
            if y not in prev:
                prev[y] = (x, h)
                q.append(y)
    if v not in prev:
        return None
    out = []
    while prev[v] is not None:
        out.append(prev[v][1])
        v = prev[v][0]
    return out[::-1]


def sym_run(X, Y, t):
    for _ in range(t):
        if X & 1:
            X, Y = (3 * X + 1) >> 1, (3 * Y) >> 1
        else:
            X, Y = X >> 1, Y >> 1
    return X, Y


def do_cyl(cyl, A, S, hrows, lab, leaves, wits, worlds, E, dosym):
    r, a = (int(x) for x in cyl.split("/"))
    rep = dict(cyl=cyl, helpers=len(hrows), leaves=len(leaves))
    bad = Counter()
    # S1
    helpers = []
    for i, j, dd, tag, a1, a2, ha, s in hrows:
        if s != 2 ** i * 3 ** j:
            bad["S1 slope"] += 1
        if ha != dd + (s * A) // S:
            bad["S1 offset"] += 1
        helpers.append((ha, s, "%s:%s" % (tag, a1)))
    # S2
    nl, nc = lab[0][0], lab[0][1]
    labels = lab[1:]
    rep["labels"], rep["components"] = nl, nc
    if len(labels) != nl:
        bad["S2 label count"] += 1
    idx = {(x, k): n for n, (x, k, c) in enumerate(labels)}
    rB, rU = idx.get(keyT(A, S)), idx.get(keyT(9 * A - 1, 9 * S))
    if rB is None or rU is None:
        bad["S2 root arm not a label"] += 1
        rep["bad"] = dict(bad)
        return rep
    adj = {}
    hk = []
    for h, (ha, s, rec) in enumerate(helpers):
        u, v = idx.get(keyT(ha, s)), idx.get(keyT(9 * ha - 1, 9 * s))
        hk.append((u, v))
        if u is None or v is None:
            bad["S2 helper arm not a label"] += 1
            continue
        adj.setdefault(u, []).append((v, h))
        adj.setdefault(v, []).append((u, h))
    comp = {}
    for s0 in range(len(labels)):
        if s0 in comp:
            continue
        comp[s0] = s0
        q = deque([s0])
        while q:
            x = q.popleft()
            for y, _ in adj.get(x, []):
                if y not in comp:
                    comp[y] = s0
                    q.append(y)
    ren = {}
    for n, (x, k, c) in enumerate(labels):
        if ren.setdefault(comp[n], c) != c:
            bad["S2 comp mismatch"] += 1
    if len(set(ren.values())) != len(ren):
        bad["S2 comp mismatch"] += 1
    # S3
    keys = set(leaves)
    tot = Fraction(0)
    for res, D in leaves:
        if res < 0 or res >= (1 << D):
            bad["S3 residue range"] += 1
        if D >= a:
            if res % (1 << a) != r:
                bad["S3 leaf outside cylinder"] += 1
            tot += Fraction(1, 1 << D)
        else:
            if r % (1 << D) != res:
                bad["S3 leaf outside cylinder"] += 1
            tot += Fraction(1, 1 << a)
            rep["clipped"] = rep.get("clipped", 0) + 1
        for e in range(D):
            if (res % (1 << e), e) in keys:
                bad["S3 nested leaves"] += 1
    if tot != Fraction(1, 1 << a) or len(keys) != len(leaves):
        bad["S3 Kraft != 2^-a"] += 1
    # S4 + SYM
    if [x for x, _ in wits] != leaves:
        bad["S4 witness leaves != leaf file"] += 1
    chains = []
    sym = Counter()
    for (res, D), ch in wits:
        cur, hs, okc = rU, [], True
        for u, v, t, ca, cb in ch:
            p = path(adj, cur, v)
            if p is None:
                okc = False
                break
            hs += p
            cur = u
        p = path(adj, cur, rB) if okc else None
        if p is None:
            okc = False
            bad["S4 broken chain"] += 1
        else:
            hs += p
        chains.append((ch, hs))
        if dosym:
            for u, v, t, ca, cb in ch:
                sym["hops"] += 1
                if t > D:
                    bad["SYM hop deeper than leaf"] += 1
                    continue
                xu, ku, _ = labels[u]
                xv, kv, _ = labels[v]
                if sym_run(xu + 3 ** ku * res, 3 ** ku << D, t) != sym_run(xv + 3 ** kv * res, 3 ** kv << D, t):
                    bad["SYM FAIL hop identity"] += 1
            sym["leaves"] += 1
            sym["chain helpers"] += len(hs)
    rep["sym"] = dict(sym)
    rep["maxdepth"] = max(D for _, D in leaves)
    # W
    maxd = rep["maxdepth"]
    leaf_of = {lf: n for n, lf in enumerate(leaves)}
    wrep = {}
    for d, N in worlds:
        step, label = make_world(d)

        def run(n, k):
            for _ in range(k):
                n = step(n)
            return n

        def val(li, j):
            x, k, _ = labels[li]
            return d * x + 3 ** k * j
        st = Counter()
        width = Counter()
        hit = set()
        ex = None
        dinv = pow(d, -1, 1 << max(maxd, a, 1))
        j0 = (d * r) % (1 << a)
        m = 0
        while st["samples"] < N:
            j = j0 + (m << a)
            m += 1
            if abs(d) > 1 and j % d == 0:
                continue
            tr = (j * dinv) % (1 << max(maxd, a))
            li = None
            for e in range(maxd + 1):
                li = leaf_of.get((tr % (1 << e), e))
                if li is not None:
                    break
            st["samples"] += 1
            if li is None:
                st["FAIL no leaf (tiling gap)"] += 1
                continue
            hit.add(li)
            ch, hs = chains[li]
            nB = d * A + S * j
            nU = 9 * nB - d
            st["identities"] += 2
            if run(nB, v2(S)) != val(rB, j) or run(nU, v2(9 * S)) != val(rU, j):
                st["FAIL root arm identity"] += 1
            for u, v, t, ca, cb in ch:
                st["identities"] += 1
                if run(val(u, j), t) != run(val(v, j), t):
                    st["FAIL hop identity"] += 1
            hl = []
            for h in hs:
                ha, s, rec = helpers[h]
                lo = d * ha + s * j
                hi = 9 * lo - d
                st["identities"] += 2
                u, v = hk[h]
                if run(lo, v2(s)) != val(u, j) or run(hi, v2(9 * s)) != val(v, j):
                    st["FAIL helper arm identity"] += 1
                hl.append((h, lo, label(lo), label(hi)))
            lb, lu = label(nB), label(nU)
            if lb is None or lu is None:
                st["FAIL label not found"] += 1
                continue
            Bt = Fraction(nB, d)
            fh = [x for x in hl if x[2] != x[3]]
            if lb == lu:
                st["qt"] += 1
                if fh:
                    st["true buyer with false helpers on its chain"] += 1
                continue
            st["qf"] += 1
            width[len(fh)] += 1
            if not fh:
                st["N1"] += 1
                continue
            st["carried"] += 1
            st["fh"] += len(fh)
            for h, lo, l0, l1 in fh:
                f = Fraction(lo, d)
                if 0 < f < (1 << E) * Bt:
                    st["price"] += 1
                if abs(f) < abs(Bt):
                    st["smaller"] += 1
            if ex is None:
                hmin = min(fh, key=lambda x: abs(x[1]))
                ex = dict(t="%d/%d" % (j, d), buyer=nB, labels=[lb, lu], nfalse=len(fh),
                          helper=dict(a=helpers[hmin[0]][0], s=helpers[hmin[0]][1], rec=helpers[hmin[0]][2],
                                      world_int=hmin[1], labels=[hmin[2], hmin[3]]))
        st["leaves hit"] = len(hit)
        wrep[str(d)] = dict(stats=dict(st), width=dict(sorted(width.items())), example=ex)
    rep["worlds"] = wrep
    rep["bad"] = dict(bad)
    return rep


def main():
    av = sys.argv[1:]
    src, out = av[0], av[1]
    single = "--single" in av
    E = int(av[av.index("--E") + 1]) if "--E" in av else 30
    ws = av[av.index("--worlds") + 1] if "--worlds" in av else "1:4,7:4,-1:12,5:12,11:8,13:8,17:8"
    worlds = [tuple(int(y) for y in x.split(":")) for x in ws.split(",")]
    K, NS = (int(x) for x in av[av.index("--shard") + 1].split("/")) if "--shard" in av else (0, 1)
    only = set(av[av.index("--only") + 1].split(",")) if "--only" in av else None
    dosym = "--nosym" not in av
    done = set()
    if "--skip" in av:                      # cylinders already present in an earlier JSONL output
        for line in open(av[av.index("--skip") + 1]):
            done.add(json.loads(line)["cyl"])
    hdr = {}
    gh = gen_helpers(src + "/helpers.tsv.gz", single, hdr)
    gl = gen_sections(src + "/labels.txt.gz", single, "labels")
    gf = gen_leaves(src + "/leaves.txt.gz", single)
    gw = gen_sections(src + "/witness.txt.gz", single, "witness")
    fo = open(out, "a")
    n = 0
    peek = next(gh, None)
    for (c2, lab), (c3, lv), (c4, wt) in zip(gl, gf, gw):
        assert c2 == c3 == c4, ("cylinder order differs", c2, c3, c4)
        c1 = c2
        if peek is not None and peek[0] == c1:      # cylinders with no used helper have no helper rows
            hrows, peek = peek[1], next(gh, None)
        else:
            hrows = []
        n += 1
        if (n - 1) % NS != K or (only and c1 not in only) or c1 in done:
            continue
        t0 = time.time()
        rep = do_cyl(c1, hdr["A"], hdr["S"], hrows, lab, lv, wt, worlds, E, dosym)
        rep["A"], rep["S"], rep["secs"] = hdr["A"], hdr["S"], round(time.time() - t0, 1)
        fo.write(json.dumps(rep) + "\n")
        fo.flush()
        w = rep.get("worlds", {})
        print("%s leaves %d hops %d bad %s qf %s %.1fs" % (c1, rep["leaves"], rep.get("sym", {}).get("hops", 0), rep["bad"] or "-",
              "/".join(str(w[k]["stats"].get("qf", 0)) for k in w), rep["secs"]), flush=True)
    print("cylinders read", n, "helper sections left over:", 0 if peek is None else 1)


if __name__ == "__main__":
    main()
