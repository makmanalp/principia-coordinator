#!/usr/bin/env python3
"""Emit the certificate as small checksummed pieces (transcription-safe). usage: emit2.py enc.json outdir groups
Pieces: hex literals of <= PIECE hex digits, each `def pNNN : ℕ` with `pNNN_ck : pNNN % 1000000007 = c` (decide +kernel).
Two pieces per file EvenCoverPieceKK.lean (imports Mathlib only). EvenCoverData assembles grammar/table/wordStream/tk_i
from the pieces and proves table_ok. EvenCoverCheckG has the tree decides; OneFamilyEvenCoverLow0 the main theorems."""
import sys, json, os, re
E = json.load(open(sys.argv[1])); out = sys.argv[2]; os.makedirs(out, exist_ok=True)
groups = [tuple(map(int, g.split('-'))) for g in sys.argv[3].split(',')]
PIECE = 6000; PER = 2; NS = 'CollatzConjecture.EvenCoverCert'; P = 1000000007
pieces = []  # hex strings without 0x
def split(h):
    """return Lean expression for the number with hex h (no 0x), as sum of pieces."""
    h = h[2:] if h.startswith('0x') else h
    parts = []
    while h:
        parts.append(h[-PIECE:]); h = h[:-PIECE]
    terms = []
    for k, s in enumerate(parts):
        s = s.lstrip('0') or '0'
        pieces.append(s); name = 'p%03d' % (len(pieces) - 1)
        terms.append(name if k == 0 else '(%s <<< %d)' % (name, 4 * PIECE * k))
    return ' + '.join(terms)
gexpr = split(E['grammar'])
texpr = [split(x) for x in E['table']]
wexpr = [split(x) for x in E['wchunks']]
tkexpr = [[split(x) for x in c[2]] for c in E['chunks']]
CRED = open(os.path.join(os.path.dirname(sys.argv[0]), 'credit.txt')).read().strip() if os.path.exists(
    os.path.join(os.path.dirname(sys.argv[0]), 'credit.txt')) else ''
files = {}
pf = []
for f in range(0, len(pieces), PER):
    idx = list(range(f, min(f + PER, len(pieces))))
    name = 'EvenCoverPiece%02d' % (f // PER); pf.append(name)
    body = '\n'.join('def p%03d : ℕ := 0x%s\ntheorem p%03d_ck : p%03d %% %d = %d := by decide +kernel\n' % (i, pieces[i], i, i, P, int(pieces[i], 16) % P) for i in idx)
    files[name] = 'import Mathlib.Tactic\n\n/-! Data pieces %s of the even-index one-family certificate (n-7ddf2dd9b7), each with a checksum. -/\n\nnamespace %s\n\n%s\nend %s\n' % (', '.join(map(str, idx)), NS, body, NS)
imp = '\n'.join('import Collatz.Community.Ledger.' + n for n in pf)
tks = '\n'.join('def tk%d : List ℕ := [%s]' % (i, ', '.join(e)) for i, e in enumerate(tkexpr))
files['EvenCoverData'] = f"""import Collatz.Community.Ledger.OneFamilyEvenCoverCore
{imp}

/-! # Even-index one-family cover: the certificate data

The 12,395 rows of n-7ddf2dd9b7 (@joaobasso; audits by @kolpakovalexander, n-a45ce0095a) in the format of
@michaelcole's `OneFamilyEvenCoverCore`: {E['nr']} grammar rules, their law table (checked by `table_ok`), the word stream
and the residue-tree token lists of {len(tkexpr)} subtrees, assembled from checksummed pieces. -/

namespace {NS}
open CollatzConjecture.OneFamilyEvenCover

def nr : ℕ := {E['nr']}
def grammar : ℕ := {gexpr}
def table : List ℕ := [{', '.join(texpr)}]
def wordStream : List ℕ := [{', '.join(wexpr)}]
{tks}

theorem table_ok : ver grammar table nr 9 = true := by decide +kernel

end {NS}
"""
for gi, (a, b) in enumerate(groups):
    body = '\n'.join(f"""theorem ok{c} : (tree table (9 + nr) wordStream 64 (toks tk{c}) {E['chunks'][c][0]} {E['chunks'][c][1]}).isSome = true := by decide +kernel
theorem row{c} {{P : ℕ → Prop}} (L : Laws P) : AtRow P {E['chunks'][c][0]} {E['chunks'][c][1]} := tree_ok L table_ok ok{c}
""" for c in range(a, b + 1))
    n = sum(E['chunks'][c][3] for c in range(a, b + 1))
    files[f'EvenCoverCheck{gi + 1}'] = f"import Collatz.Community.Ledger.EvenCoverData\n\n/-! Kernel checks of subtrees {a} to {b} ({n} leaf classes) of the even-index one-family certificate. -/\n\nnamespace {NS}\nopen CollatzConjecture.OneFamilyEvenCover\n\n{body}\nend {NS}\n"
main = open(os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), '..', 'lean', 'OneFamilyEvenCoverLow0.lean')).read()
main = re.sub(r'(import Collatz\.Community\.Ledger\.EvenCoverCertCheck\d+\n)+',
              ''.join(f'import Collatz.Community.Ledger.EvenCoverCheck{i + 1}\n' for i in range(len(groups))), main)
files['OneFamilyEvenCoverLow0'] = main
for k, v in files.items():
    open(os.path.join(out, k + '.lean'), 'w').write(v)
print(len(pieces), 'pieces', len(pf), 'piece files; max file', max(len(v) for v in files.values()), 'Data', len(files['EvenCoverData']))
