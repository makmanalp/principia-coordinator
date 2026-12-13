"""Own stdlib reader of the landed comp-five certificate data (Lean source = data, never built or run).

Reads, from a directory of fetched Lean files:
  Row314CompFiveHeaders{,0..4}.lean      -> header : index -> (constant, slope, fee)   (4865 claims)
  Row314CompFiveSelectorChapter{0,1}     -> rootK, priorK (list of root ids), treeK
  Row314CompFiveLocateChapter{0,1}       -> choicesK (list of take ids)
  Row314CompFivePackets0..13             -> book nodes (claim, clock, deps, edges), via Row314EnvelopePacked.decode
Definitions mirrored (read from source): ThreeHeightSixGateCertificates.{value,upper,endpoint,Gate.entry/exit},
Row314EnvelopePacked.{inverse,decode,materialize}, Row314EnvelopeFootprintCover.sub, Row224HeightThreeDAG.{offset,stride}.
"""
import re, os, sys

CLAIM = re.compile(r"⟨⟨(\d+),\s*(\d+)⟩,\s*(\d+)⟩")


def read(d, name):
    with open(os.path.join(d, name + ".lean"), encoding="utf-8") as f:
        return f.read()


# ---------------------------------------------------------------- headers
def parse_if(expr, i):
    """Evaluate the `if i<N then A else B` tree of headerCore at i; returns (block, local)."""
    s = expr.strip()
    while s.startswith("(") and matching(s, 0) == len(s) - 1:
        s = s[1:-1].strip()
    m = re.match(r"if i<(\d+) then ", s)
    if not m:
        m2 = re.match(r"h(\d+) \(i%32\)$", s)
        assert m2, s[:80]
        return int(m2.group(1)), i % 32
    N = int(m.group(1))
    rest = s[m.end():]
    a_end = split_then_else(rest)
    A = rest[:a_end]
    B = rest[a_end + len(" else "):]
    return parse_if(A if i < N else B, i)


def matching(s, k):
    depth = 0
    for j in range(k, len(s)):
        if s[j] == "(":
            depth += 1
        elif s[j] == ")":
            depth -= 1
            if depth == 0:
                return j
    return -1


def split_then_else(rest):
    depth = 0
    j = 0
    while j < len(rest):
        c = rest[j]
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        elif depth == 0 and rest.startswith(" else ", j):
            return j
        j += 1
    raise ValueError("no else")


def load_headers(d):
    blocks = {}
    for k in range(5):
        src = read(d, "Row314CompFiveHeaders%d" % k)
        for m in re.finditer(r"def h(\d+) \(i : ℕ\) : Option Claim := \(#\[(.*?)\] : Array Claim\)", src, re.S):
            blocks[int(m.group(1))] = [tuple(int(x) for x in c) for c in CLAIM.findall(m.group(2))]
    src = read(d, "Row314CompFiveHeaders")
    core = re.search(r"def headerCore \(i : ℕ\) : Option Claim :=\s*(.*?)\n\ndef header", src, re.S).group(1)
    hdr = {}
    for i in range(4865):
        b, l = parse_if(core, i)
        hdr[i] = blocks[b][l]
    return hdr, blocks


# ---------------------------------------------------------------- trees
def parse_tree(s):
    toks = re.findall(r"\(|\)|\.leaf|\.prior|\.two|\.three|\d+", s)
    pos = [0]

    def node():
        t = toks[pos[0]]
        if t == "(":
            pos[0] += 1
            r = node()
            assert toks[pos[0]] == ")"
            pos[0] += 1
            return r
        pos[0] += 1
        if t in (".leaf", ".prior"):
            v = int(toks[pos[0]]); pos[0] += 1
            return (t[1:], v)
        if t == ".two":
            return ("two", node(), node())
        if t == ".three":
            return ("three", node(), node(), node())
        raise ValueError(t)

    r = node()
    assert pos[0] == len(toks)
    return r


def load_selectors(d):
    roots, priors, trees = {}, {}, {}
    for ch in (0, 1):
        src = read(d, "Row314CompFiveSelectorChapter%d" % ch)
        for m in re.finditer(r"def root(\d+) : Claim := (⟨⟨\d+, \d+⟩, \d+⟩)", src):
            roots[int(m.group(1))] = tuple(int(x) for x in CLAIM.match(m.group(2)).groups())
        for m in re.finditer(r"private def prior(\d+) : Array Claim := (.*)", src):
            priors[int(m.group(1))] = [int(x) for x in re.findall(r"push root(\d+)", m.group(2))]
        for m in re.finditer(r"private def tree(\d+) : Tree := (.*)", src):
            trees[int(m.group(1))] = parse_tree(m.group(2))
    choices = {}
    for ch in (0, 1):
        src = read(d, "Row314CompFiveLocateChapter%d" % ch)
        for m in re.finditer(r"private def choices(\d+) : Directory := (.*)", src):
            choices[int(m.group(1))] = [int(x) for x in re.findall(r"push take(\d+)", m.group(2))]
        for m in re.finditer(r"def take(\d+) : ℕ → Option Contact :=\s*locate Row314CompFiveData.header prior(\d+) choices(\d+) tree(\d+) root(\d+)", src):
            assert len(set(m.groups())) == 1, m.groups()
    return roots, priors, trees, choices


# ---------------------------------------------------------------- Collatz forms
def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def endpoint(form, j):
    c, s = form
    odd = 0
    x = c
    for _ in range(j):
        if x % 2:
            odd += 1
        x = T(x)
    return (x, 3 ** odd * (s // 2 ** j))


def upper(form):
    c, s = form
    return (max(9 * c - 1, 0), 9 * s)


def gate_entry(g):
    form, clocks, back = g
    return endpoint(upper(form) if back else form, clocks)


def gate_exit(g):
    form, clocks, back = g
    return endpoint(form if back else upper(form), clocks)


def inverse(k, bits, f):
    for _ in range(k):
        if bits % 2 == 0:
            f = (2 * f[0], 2 * f[1])
        else:
            f = ((2 * f[0] - 1) // 3, (2 * f[1]) // 3)
        bits //= 2
    return f


def log2(n):
    return n.bit_length() - 1 if n > 0 else 0


def decode(base, v, words):
    out = []
    for w in words:
        bits, tag = w // base, w % base
        j = log2(bits)
        src = inverse(j, bits, v)
        back = tag % 2 == 1
        gform = ((src[0] + 1) // 9, src[1] // 9) if back else src
        g = (gform, j, back)
        prior = None if tag // 2 == 0 else tag // 2 - 1
        out.append((g, prior))
        v = gate_exit(g)
    return out


PKT = re.compile(r"⟨(\d+),\[([\d,]*)\],\[([\d,]*)\]⟩")


def load_book(d, hdr):
    book = {}
    for k in range(14):
        src = read(d, "Row314CompFivePackets%d" % k)
        raws = {int(m.group(1)): m.group(2) for m in re.finditer(r"def raw(\d+) : List Packet := \[(.*?)\]\n\n", src, re.S)}
        starts = {int(m.group(1)): int(m.group(2)) for m in re.finditer(r"def chunk(\d+) : List Node := materialize header (\d+) raw(\d+)", src)}
        for r, body in raws.items():
            i = starts[r]
            for m in PKT.finditer(body):
                clock = int(m.group(1))
                deps = [int(x) for x in m.group(2).split(",") if x]
                words = [int(x) for x in m.group(3).split(",") if x]
                c, s, fee = hdr.get(i, (0, 0, 0))
                es = decode(2 * (len(deps) + 1), endpoint((c, s), clock), words)
                assert i not in book
                book[i] = dict(claim=(c, s, fee), clock=clock, deps=deps, edges=es)
                i += 1
    return book


def connects(a, gates, b):
    for g in gates:
        if a != gate_entry(g):
            return False
        a = gate_exit(g)
    return a == b


def check_node(n, i, hdr):
    """Mirror of Node.Valid's affine part (deps earlier, walk connects, primitive Cost)."""
    c, s, fee = n["claim"]
    if hdr[i] != n["claim"] or not (c > 0 and s % 2 ** n["clock"] == 0):
        return False
    if not all(k < i for k in n["deps"]):
        return False
    gates = [e[0] for e in n["edges"]]
    if not connects(endpoint((c, s), n["clock"]), gates, endpoint(upper((c, s)), n["clock"])):
        return False
    for (g, prior) in n["edges"]:
        (gc, gs), clocks, _ = g
        if not (gc > 0 and gs % 2 ** clocks == 0):
            return False
        if prior is None:
            if not (gc % 576 == 82 and gs % 576 == 0 and gc <= fee * c and gs <= fee * s):
                return False
        else:
            dc, ds, dfee = hdr[n["deps"][prior]]
            off = (gc - dc) // ds if gc >= dc else 0
            if not (dc + ds * off == gc and gs % ds == 0 and dfee * gc <= fee * c and dfee * gs <= fee * s):
                return False
    return True


if __name__ == "__main__":
    d = sys.argv[1]
    hdr, blocks = load_headers(d)
    assert all(hdr[i] == blocks[i // 32][i % 32] for i in range(4865)), "header if-tree is not i//32"
    roots, priors, trees, choices = load_selectors(d)
    assert all(priors[k] == choices[k] for k in priors), "prior/choices mismatch"
    book = load_book(d, hdr)
    print("headers", len(hdr), "roots", len(roots), "trees", len(trees), "book nodes", len(book))
    bad = [i for i in sorted(book) if not check_node(book[i], i, hdr)]
    print("nodes failing my affine re-check:", len(bad), bad[:10])
