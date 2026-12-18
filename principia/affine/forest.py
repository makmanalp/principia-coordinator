"""The forest engine over 2-adic cylinders.

A node is a class t = res mod 2^d.  Going one binary digit down applies one shortcut step to every label (vertex
a + 3^k t); labels whose forms become equal are identified and their helper components joined.  A node is a *leaf* when
the components of the two arms (T(B): component 0, T(9B-1): component 1) are joined; its *witness* is a chain of hops
"C u v" (labels u, v with equal forms on the leaf; comp(u_1) = 0, comp(v_i) = comp(u_{i+1}) at depth 0, comp(v_m) = 1).

Two engines with the same semantics and the same output (leaves in bit-0-first DFS order, identical witness chains):
  * `py_forest`: pure Python (reference; small pools and tests);
  * the C core forest.c (192-bit constants), compiled with `cc -O2` on demand into a cache folder, driven per cylinder
    t = c mod 2^P in parallel and merged back into one DFS-ordered list (`run_forest`).  Leaves shallower than P show
    up in several cylinders and are deduplicated; the merge order is the bit-reversed residue order.
Design after DreamingOfClouds' fx/fx4 + merge.py (cylinder runs, bit-reversed merge; read as a specification only, see
the README credits); the C core is Dingus33's forest.c.
"""
from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from principia import flags

HERE = Path(__file__).resolve().parent
C_SRC = HERE / "forest.c"


class ForestResult:
    def __init__(self, leaves, wit, opened, nodes=0):
        self.leaves = leaves    # [(res, d)] in DFS order
        self.wit = wit          # [[(u, v), ...]] per leaf (or None)
        self.opened = opened    # [(res, d)] open at the limit
        self.nodes = nodes

    def leaf_text(self):
        return "".join("%d %d\n" % x for x in self.leaves)

    def wit_text(self):
        out = []
        for (r, d), ch in zip(self.leaves, self.wit):
            out.append("L %d %d\n" % (r, d))
            out.extend("C %d %d\n" % h for h in ch)
        return "".join(out)


def dfs_key(leaf):
    """bit-0-first DFS order of disjoint cylinders = order of the bit-reversed residue (64 bits)."""
    r, d = leaf
    return int(format(r, "064b")[::-1], 2)


def in_domain(res, d, classes):
    if classes is None:
        return True
    return any((res - r) % (1 << min(d, b)) == 0 for r, b in classes)


def cylinder_classes(c, P, classes):
    """the classes inside the cylinder t = c mod 2^P (intersection with a class list, or the cylinder itself)."""
    if classes is None:
        return [(c, P)]
    out = []
    for r, b in classes:
        if b <= P:
            if (c - r) % (1 << b) == 0:
                out.append((c, P))
        elif r % (1 << P) == c:
            out.append((r, b))
    return sorted(set(out))

# ------------------------------------------------------------------ pure Python engine


def py_forest(L, ncomp, limit, classes=None, witness=True, maxnodes=0):
    """L: [(const, k, comp)] (label 0 in comp 0, first label of comp 1 = second arm).  Same output as forest.c."""
    nv = len(L)
    comp0 = [c for a, k, c in L]
    by_comp = {}
    for i, c in enumerate(comp0):
        by_comp.setdefault(c, []).append(i)
    levels = [[(a, k, c) for a, k, c in L]]
    maps = [list(range(nv))]
    leaves, wits, opened = [], [], []
    state = {"nodes": 0}

    def advance(d, bit):
        par = {}

        def find(x):
            while par.get(x, x) != x:
                x = par[x]
            return x
        old, nx, seen, newidx = levels[d], [], {}, []
        for a, k, c in old:
            if bit:
                a += 3 ** k
            if a & 1:
                a, k = (3 * a + 1) >> 1, k + 1
            else:
                a >>= 1
            j = seen.get((a, k))
            if j is None:
                seen[(a, k)] = len(nx)
                newidx.append(len(nx))
                nx.append([a, k, c])
            else:
                x, y = find(nx[j][2]), find(c)
                if x != y:
                    par[x] = y
                newidx.append(j)
        for cell in nx:
            cell[2] = find(cell[2])
        del levels[d + 1:]
        levels.append([tuple(x) for x in nx])
        if witness:
            del maps[d + 1:]
            maps.append([newidx[m] for m in maps[d]])
        return find

    def chain(d):
        md = maps[d]
        cells = {}
        for i in range(nv):
            cells.setdefault(md[i], []).append(i)
        dist, prev, q, cseen = {0: 0}, {}, [0], set()
        qi = 0
        while qi < len(q) and 1 not in dist:
            a = q[qi]
            qi += 1
            for u in by_comp.get(a, []):
                x = md[u]
                if x in cseen:
                    continue
                cseen.add(x)
                for v in cells[x]:
                    b = comp0[v]
                    if b not in dist:
                        dist[b] = dist[a] + 1
                        prev[b] = (a, u, v)
                        q.append(b)
        assert 1 in dist
        out, b = [], 1
        while b != 0:
            a, u, v = prev[b]
            out.append((u, v))
            b = a
        return out[::-1]

    def visit(d, res, lo, hi):
        if maxnodes and state["nodes"] >= maxnodes:
            raise RuntimeError("maxnodes reached")
        state["nodes"] += 1
        if lo == hi:
            leaves.append((res, d))
            if witness:
                wits.append(chain(d))
            return
        if d == limit:
            opened.append((res, d))
            return
        for bit in (0, 1):
            r2 = res | (bit << d)
            if not in_domain(r2, d + 1, classes):
                continue
            find = advance(d, bit)
            visit(d + 1, r2, find(lo), find(hi))

    visit(0, 0, 0, 1)
    return ForestResult(leaves, wits if witness else None, opened, state["nodes"])

# ------------------------------------------------------------------ C engine


def cache_dir():
    base = flags.get("PRINCIPIA_AFFINE_CACHE") or os.path.join(
        os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"), "principia-affine")
    return Path(base)


def compile_c(force=False):
    """path of the compiled C core (cc -O2), or None when no compiler is available."""
    src = C_SRC.read_bytes()
    exe = cache_dir() / ("forest-%s" % hashlib.sha256(src).hexdigest()[:12])
    if exe.exists() and not force:
        return exe
    cc = shutil.which(os.environ.get("CC", "cc"))
    if not cc:
        return None
    exe.parent.mkdir(parents=True, exist_ok=True)
    tmp = exe.with_suffix(".tmp%d" % os.getpid())
    r = subprocess.run([cc, "-O2", "-o", str(tmp), str(C_SRC)], capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError("cc failed: " + r.stderr[-2000:])
    os.replace(tmp, exe)
    return exe


def _parse_wit(path):
    blocks = []
    with open(path) as fh:
        for line in fh:
            w = line.split()
            if w[0] == "L":
                blocks.append(((int(w[1]), int(w[2])), []))
            else:
                blocks[-1][1].append((int(w[1]), int(w[2])))
    return blocks


def c_forest_one(exe, labels_path, limit, classes, tmpdir, tag, witness=True):
    """one C run (optionally restricted to classes); returns (blocks [(leaf, chain)], opened, summary line)."""
    env = dict(os.environ)
    lv = os.path.join(tmpdir, "l_%s.txt" % tag)
    op = os.path.join(tmpdir, "o_%s.txt" % tag)
    env.update(LEAVES=lv, OPEN=op)
    if witness:
        env["WIT"] = os.path.join(tmpdir, "w_%s.txt" % tag)
    if classes is not None:
        cf = os.path.join(tmpdir, "c_%s.txt" % tag)
        with open(cf, "w", newline="\n") as f:
            f.writelines("%d %d\n" % rb for rb in classes)
        env["CLASSES"] = cf
    with open(labels_path) as fin:
        r = subprocess.run([str(exe), str(limit)], stdin=fin, env=env, capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError("forest core failed (%s): %s" % (tag, r.stderr[-1000:]))
    head = r.stdout.splitlines()[0]
    if not head.startswith("DONE"):
        raise RuntimeError("forest core: " + head)
    with open(lv) as fh:
        leaves = [tuple(map(int, l.split())) for l in fh]
    if witness:
        blocks = _parse_wit(env["WIT"])
        assert [b[0] for b in blocks] == leaves
    else:
        blocks = [(x, None) for x in leaves]
    with open(op) as fh:
        opened = [tuple(map(int, l.split())) for l in fh]
    return blocks, opened, head


def merge(parts, P):
    """merge per-cylinder outputs into one DFS-ordered result; leaves shallower than P are deduplicated (their chains
    must agree)."""
    seen, blocks, opened = {}, [], []
    for bl, op in parts:
        opened += op
        for leaf, ch in bl:
            if leaf in seen:
                assert leaf[1] < P and seen[leaf] == ch, ("cylinder outputs disagree", leaf)
                continue
            seen[leaf] = ch
            blocks.append((leaf, ch))
    blocks.sort(key=lambda b: dfs_key(b[0]))
    opened.sort(key=dfs_key)
    return blocks, opened


def run_forest(labels_path, limit, classes=None, P=0, jobs=1, engine="auto", witness=True, log=None):
    """forest over all t (or inside `classes`), split into the 2^P cylinders t = c mod 2^P, `jobs` at a time.
    engine: 'c', 'py' or 'auto' (C when a compiler is available)."""
    exe = None
    if engine in ("c", "auto"):
        exe = compile_c()
        if exe is None and engine == "c":
            raise RuntimeError("no C compiler (set CC) and engine 'c' requested")
    if exe is None:
        from .labels import read_labels
        L, nc = read_labels(labels_path)
        if P:
            parts = []
            for c in range(1 << P):
                cl = cylinder_classes(c, P, classes)
                if cl:
                    r = py_forest(L, nc, limit, cl, witness)
                    parts.append((list(zip(r.leaves, r.wit or [None] * len(r.leaves))), r.opened))
            blocks, opened = merge(parts, P)
            return ForestResult([b[0] for b in blocks], [b[1] for b in blocks] if witness else None, opened)
        return py_forest(L, nc, limit, classes, witness)
    tmpdir = tempfile.mkdtemp(prefix="affine-forest-")
    try:
        if P == 0:
            tasks = [("all", classes)]
        else:
            tasks = [(str(c), cylinder_classes(c, P, classes)) for c in range(1 << P)]
            tasks = [t for t in tasks if t[1]]

        def go(t):
            bl, op, head = c_forest_one(exe, labels_path, limit, t[1], tmpdir, t[0], witness)
            if log:
                log("cylinder %s: %s" % (t[0], head))
            return bl, op
        with ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
            parts = list(ex.map(go, tasks))
        blocks, opened = merge(parts, P)
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)
    return ForestResult([b[0] for b in blocks], [b[1] for b in blocks] if witness else None, opened)
