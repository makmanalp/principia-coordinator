r"""Independent rebuild of the Floor ticket-class catalogue from the landed Lean ledger text (Pandoro72, audit #155).

Own code: does not import principia/affine.  Parses, from the Lean files in LEAN_DIR:
  * Row314JointInteriorCore.lean: `inductive PathData` (the books whose receipts give JointInterior.Donors) and the
    definition `def Donors (b) := exists rs, PathData rs /\ exists r in rs, b % r.gate.form.slope = r.gate.form.constant % slope`;
  * Row314InteriorBooks*.lean: `def <book> : List Receipt := [...]` (brackets matched across lines; each top-level
    element must have the shape <<<constant,slope>,clocks,bool>,witness>, i.e. Receipt.gate.form = <constant, slope>);
  * Row314DirectSupport.lean: `inductive Donors` constructors `| gateN (t : N) : Donors (a+m*t)`;
  * Row314OwnThreeCore.lean: `def Raised (b) := b%P=h \/ ...`.
Writes catalogue_rebuilt.tsv (x y start receipt, the shipped snapshot's layout) and raised.tsv, and prints a diff
against principia/affine/data/catalogue.tsv.
usage: python3 -I rebuild_catalogue.py LEAN_DIR OUTDIR [SNAPSHOT_TSV]"""
import os
import re
import sys

LEAN, OUT = sys.argv[1], sys.argv[2]
SNAP = sys.argv[3] if len(sys.argv) > 3 else None


def text(name):
    return open(os.path.join(LEAN, name), encoding="utf-8").read()


def match_close(s, i, op, cl):
    """index of the bracket closing s[i] == op."""
    depth = 0
    for j in range(i, len(s)):
        if s[j] == op:
            depth += 1
        elif s[j] == cl:
            depth -= 1
            if depth == 0:
                return j
    raise ValueError("unbalanced")


def top_elements(body):
    """split the inside of [ ... ] into top-level <...> elements."""
    out, i = [], 0
    while i < len(body):
        c = body[i]
        if c == "⟨":
            j = match_close(body, i, "⟨", "⟩")
            out.append(body[i:j + 1])
            i = j + 1
        elif c in ", \n\t":
            i += 1
        else:
            raise ValueError("unexpected %r in list body near %r" % (c, body[i:i + 40]))
    return out


RECEIPT = re.compile(r"⟨⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩,(none|some .*)⟩\Z", re.S)

# --- books
books = {}
files = sorted(f for f in os.listdir(LEAN) if re.match(r"Row314InteriorBooks\d+\.lean$", f))
for f in files:
    s = text(f)
    ns = re.findall(r"^namespace (\S+)", s, re.M)
    assert ns == ["CollatzConjecture.Row314JointInterior"], (f, ns)
    for m in re.finditer(r"def (\w+) : List Receipt := \[", s):
        name = m.group(1)
        lb = m.end() - 1
        rb = match_close(s, lb, "[", "]")
        elems = top_elements(s[lb + 1:rb])
        rs = []
        for e in elems:
            r = RECEIPT.match(e)
            if not r:
                raise ValueError("receipt shape %s: %r" % (name, e[:80]))
            rs.append((int(r.group(1)), int(r.group(2))))
        assert name not in books, name
        books[name] = rs

core = text("Row314JointInteriorCore.lean")
blk = core[core.index("inductive PathData"):core.index("def Donors")]
path = re.findall(r"\|\s*(\w+)\s*:\s*PathData\s+(\w+)", blk)
pathbooks = [b for _, b in path]
assert len(set(pathbooks)) == len(pathbooks)
donors_def = re.search(r"def Donors \(b : ℕ\) : Prop := (.*)", core).group(1).strip()
assert donors_def == ("∃ rs, PathData rs ∧ ∃ r∈rs, b%r.gate.form.slope=r.gate.form.constant%r.gate.form.slope"), donors_def
missing = [b for b in pathbooks if b not in books]
assert not missing, missing

# --- direct gates
ds = text("Row314DirectSupport.lean")
dblk = ds[ds.index("inductive Donors"):ds.index("theorem")]
gates = [(int(i), int(a), int(m)) for i, a, m in
         re.findall(r"\|\s*gate(\d+)\s*\(t : ℕ\)\s*:\s*Donors\s*\((\d+)\+(\d+)\*t\)", dblk)]
assert len(gates) == dblk.count("|"), "unparsed DirectSupport constructor"

# --- Raised
oc = text("Row314OwnThreeCore.lean")
rdef = re.search(r"def Raised \(b : ℕ\) : Prop := (.*)", oc).group(1)
raised = [(int(h), int(P)) for P, h in re.findall(r"b%(\d+)=(\d+)", rdef)]
assert rdef.count("∨") == len(raised) - 1

os.makedirs(OUT, exist_ok=True)
cat = {}
dup = 0
for b in pathbooks:
    for j, (c, y) in enumerate(books[b]):
        key = (c % y, y, 0)
        if key in cat:
            dup += 1
            continue
        cat[key] = "I:%s:%d:%d:%d" % (b, j, c, y)
for i, a, m in gates:
    cat.setdefault((a % m, m, a), "D:gate%d:%d:%d:%d" % (i, i, a, m))
with open(os.path.join(OUT, "catalogue_rebuilt.tsv"), "w") as f:
    f.write("# x\ty\tstart\treceipt   (Interior: start 0; Direct gate: start = gate constant)\n")
    for k in sorted(cat):
        f.write("%d\t%d\t%d\t%s\n" % (k + (cat[k],)))
with open(os.path.join(OUT, "raised.tsv"), "w") as f:
    for h, P in raised:
        f.write("%d\t%d\n" % (h, P))
nrec = sum(len(books[b]) for b in pathbooks)
print("books defined", len(books), "PathData books", len(pathbooks), "receipts in PathData books", nrec,
      "distinct Interior classes", nrec - dup, "Direct gates", len(gates), "catalogue rows", len(cat))
print("books defined but not PathData:", sorted(set(books) - set(pathbooks)))
print("Raised (h, P):", raised)
if SNAP:
    snap = {}
    for line in open(SNAP):
        if line.startswith("#") or not line.strip():
            continue
        x, y, st, rec = line.rstrip("\n").split("\t")
        snap[(int(x), int(y), int(st))] = rec
    only_r = sorted(set(cat) - set(snap))
    only_s = sorted(set(snap) - set(cat))
    recdiff = sorted(k for k in set(cat) & set(snap) if cat[k] != snap[k])
    print("snapshot rows", len(snap), "| only rebuilt", len(only_r), "| only snapshot", len(only_s),
          "| same class, different receipt", len(recdiff))
    for k in only_r[:10]:
        print("  only rebuilt", k, cat[k])
    for k in only_s[:10]:
        print("  only snapshot", k, snap[k])
    for k in recdiff[:10]:
        print("  receipt", k, cat[k], "vs", snap[k])
