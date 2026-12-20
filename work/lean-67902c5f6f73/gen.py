"""Generate Row314Owner2815Labels.lean from core.lean and the two landed receipt files."""
import re
import sys

D = sys.argv[1]
Wd = sys.argv[2]
A = 362313774226
S = 1391569403904


def cases(f: str) -> list[tuple[str, int, int, str]]:
    out = []
    for l in open(f):
        m = re.match(r'def (\S+) : Chain := ⟨⟨(\d+),(\d+)⟩,(\d+),\[(.*)\],(\d+)⟩', l.strip())
        if not m:
            continue
        n, c, s, _a, h, _b = m.groups()
        c, s = int(c), int(s)
        q, rem = divmod(c - A, S)
        d = (s // S).bit_length() - 1
        assert rem == 0 and s == S << d and q < 2**d
        out.append((n, q, d, 'merger' if h == '' else 'local'))
    return out


core = open(Wd + '/core.lean').read()
head = core.split('-- test instances')[0]
L = [head]


def emit(ns: str, tag: str, lst: list[tuple[str, int, int, str]]) -> None:
    for n, q, d, kind in lst:
        C = f'{ns}.{n}'
        if kind == 'merger':
            L.append(f'''/-- {tag} merger: `u ≡ {q} (mod 2^{d})`. -/
theorem {tag}_merger_{q} {{W : ℕ → ℕ}} : ClassPaid W {q} {d} :=
  merger {C} rfl {C}_valid (by decide +kernel) (by decide +kernel)
''')
        else:
            L.append(f'''/-- {tag} unshielded Local: `u ≡ {q} (mod 2^{d})`, given cheaper helpers. -/
theorem {tag}_local_{q} {{W : ℕ → ℕ}}
    (cheap : ∀ z, ∀ h ∈ {C}.hops, W (value h.form z) < W (terminal ({q} + 2 ^ {d} * z))) :
    ClassPaid W {q} {d} :=
  local_chain {C} {C}_valid {C}_small (by decide +kernel) (by decide +kernel) cheap
''')


c22 = cases(D + '/depth22.lean')
ca = cases(D + '/adaptive.lean')
L.append('/-! ## The 30 merged or Local depth-22 children of n-95b4cc65d9 -/\n')
emit('Row314RefinedLocalDepth22', 'd22', c22)
L.append('/-! ## The 34 merged or Local adaptive pieces of n-b17e2b58fe -/\n')
emit('Row314AdaptiveLocalReceipts', 'ad', ca)
byres = {q: (n, kind) for n, q, d, kind in c22}
L.append('''/-! ## The 29 whole depth-20 labels of n-95b4cc65d9

Each label is the four-child combine of its table row. Merged children are discharged;
a Local child needs the helper-cheapness hypothesis `cheapN`; a Keep-absent child enters
as the explicit hypothesis `keepN : ClassPaid W N 22` (the exact Floor/Middle catalogue CRT
exclusion plus the unmarked off-Shield comparison, not yet in Lean). -/
''')
for l in open(D + '/table22.txt'):
    cells = [x.strip() for x in l.strip().strip('|').split('|')]
    r = int(cells[0])
    hyps, args = [], []
    for k, lab in enumerate(cells[1:]):
        res = r + k * 2**20
        if lab == 'Keep absent':
            assert res not in byres
            hyps.append(f'(keep{res} : ClassPaid W {res} 22)')
            args.append(f'keep{res}')
        else:
            n, kind = byres[res]
            assert (kind == 'merger') == (lab == 'Merged terminal')
            if kind == 'merger':
                args.append(f'd22_merger_{res}')
            else:
                hyps.append(f'(cheap{res} : ∀ z, ∀ h ∈ Row314RefinedLocalDepth22.{n}.hops,\n'
                            f'      W (value h.form z) < W (terminal ({res} + 2 ^ 22 * z)))')
                args.append(f'(d22_local_{res} cheap{res})')
    hs = '\n    '.join(hyps)
    L.append(f'''theorem label_{r} {{W : ℕ → ℕ}}
    {hs} :
    ClassPaid W {r} 20 :=
  four {args[0]} {args[1]} {args[2]} {args[3]}
''')
L.append('#print axioms four\n#print axioms d22_merger_1481396\n#print axioms label_432820\n\n'
         'end CollatzConjecture.Row314Owner2815Labels\n')
open(Wd + '/Row314Owner2815Labels.lean', 'w').write('\n'.join(L))
