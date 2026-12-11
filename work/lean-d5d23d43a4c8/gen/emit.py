#!/usr/bin/env python3
"""Write the Lean files from out/enc.json. usage: emit.py outdir groups  (groups like 0-3,4-7,8-11: chunk ranges per check file)"""
import sys, json, os
out = sys.argv[1]
E = json.load(open(os.path.join(out, 'enc.json')))
groups = [tuple(map(int, g.split('-'))) for g in sys.argv[2].split(',')]
NS = 'CollatzConjecture.EvenCoverCert'
CORE = 'Collatz.Community.Ledger.OneFamilyEvenCoverCore'
CRED = ('Certificate: the 12,395 rows of n-7ddf2dd9b7 by @joaobasso (even_rows.tsv, SHA-256 '
        'cf27b08ae5aebb0c34ccf4d13e7a3bde4a65ebcb44fdc395ee2f2fc0728ecbf1; audited by @kolpakovalexander, '
        'n-a45ce0095a), checked with the format and soundness theorems of @michaelcole\'s '
        '`OneFamilyEvenCoverCore`, re-encoded as a new grammar.')
def lst(xs, ind='  '):
    return '[' + (',\n' + ind).join(xs) + ']'
files = {}
nr = E['nr']
files['EvenCoverCertTable'] = f"""import {CORE}

/-! # Even-index one-family cover: grammar and law table

{CRED} {nr} grammar rules (20-bit rules, two 10-bit children) and their law table (32 entries of six
32-bit fields per chunk). `table_ok` checks every entry against its two children with `ver`. -/

namespace {NS}
open CollatzConjecture.OneFamilyEvenCover

def nr : ℕ := {nr}

def grammar : ℕ := {E['grammar']}

def table : List ℕ := {lst(E['table'])}

theorem table_ok : ver grammar table nr 9 = true := by decide +kernel

end {NS}
"""
w = E['wchunks']; half = (len(w) + 1) // 2
files['EvenCoverCertWordsA'] = f"""import {CORE}

/-! # Even-index one-family cover: word stream, part A

{CRED} 10-bit symbols in chunks of 2048, words ended by 0 (chunks 0 to {half - 1}). -/

namespace {NS}

def wordsA : List ℕ := {lst(w[:half])}

end {NS}
"""
files['EvenCoverCertWordsB'] = f"""import Collatz.Community.Ledger.EvenCoverCertWordsA

/-! # Even-index one-family cover: word stream, part B

{CRED} Chunks {half} to {len(w) - 1}, and the whole stream `wordStream`. -/

namespace {NS}

def wordsB : List ℕ := {lst(w[half:])}

def wordStream : List ℕ := wordsA ++ wordsB

end {NS}
"""
chunks = E['chunks']
names = {}
for gi, (a, b) in enumerate(groups):
    body = []
    tot = 0
    for c in range(a, b + 1):
        r, h, tk, n = chunks[c]
        tot += n
        names[c] = f'row{c}'
        body.append(f"""def tk{c} : List ℕ := {lst(tk)}

/-- Kernel check of the {n} leaf classes of the subtree at `r = {r}`, `h = {h}`. -/
theorem ok{c} : (tree table (9 + nr) wordStream 64 (toks tk{c}) {r} {h}).isSome = true := by decide +kernel

theorem row{c} {{P : ℕ → Prop}} (L : Laws P) : AtRow P {r} {h} := tree_ok L table_ok ok{c}
""")
    files[f'EvenCoverCertCheck{gi + 1}'] = f"""import Collatz.Community.Ledger.EvenCoverCertTable
import Collatz.Community.Ledger.EvenCoverCertWordsB

/-! # Even-index one-family cover: kernel checks {gi + 1} of {len(groups)}

{CRED} Subtrees {a} to {b} of the residue tree, {tot} leaf classes. -/

namespace {NS}
open CollatzConjecture.OneFamilyEvenCover

""" + '\n'.join(body) + f"\nend {NS}\n"
assert sorted(names) == list(range(len(chunks)))
def term(t):
    if t[0] == 'C':
        return f'(row{t[1]} L)'
    _, p, r, h, ch = t
    f = 'splitTwo' if p == 2 else 'splitThree'
    return f'({f} (r := {r}) (h := {h}) ' + ' '.join(term(c) for c in ch) + ')'
imports = '\n'.join(f'import Collatz.Community.Ledger.EvenCoverCertCheck{i + 1}' for i in range(len(groups)))
files['OneFamilyEvenCoverLow0'] = f"""{imports}
import Collatz.Ledger.BasinDensityBridge
import Collatz.Ledger.PhaseCorrection

/-! # Low0 alone gives `P n ↔ P 1`: the even-index one-family cover

{CRED}

* `bounded_cover_even`: for a shortcut-invariant `P` and `n ≡ 3 (mod 4)`, the comparisons
  `P B ↔ P (9 B - 1)` at the even-index parents `B = 10 + 288 k < 196609 n` give a positive `y < n` with
  `P n ↔ P y`.
* `invariant_of_low0`: the comparisons at every `10 + 288 k` (Low0) give `P n ↔ P 1` for every positive `n`.
* `collatz_iff_low0`: the Collatz conjecture is equivalent to Low0 for `ReachesOne`.

This is a restatement of the conjecture on half of profile (2;1,4): no comparison is proved here. The proofs
follow `OneFamilyReduction` (strong induction; even `n` halves; `n = 4 k + 1` drops to `3 k + 1`), with the
residue tree of the even certificate (`row0` .. `row{len(chunks) - 1}`, assembled below by `splitTwo` /
`splitThree`). -/

namespace {NS}
open CollatzConjecture.OneFamilyEvenCover

/-- The root row: the whole residue tree is certified. -/
theorem root_row {{P : ℕ → Prop}} (L : Laws P) : AtRow P 0 1 :=
  {term(E['skel'])}

private theorem step_eq (n : ℕ) : shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

theorem laws_of_invariant {{P : ℕ → Prop}} (hp : ∀ n, P n ↔ P (shortcutStep n)) : Laws P := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have e : shortcutStep (2 * k) = k := by
      rw [step_eq, if_pos ⟨k, by ring⟩]
      omega
    have := hp (2 * k)
    rwa [e] at this
  · have e : shortcutStep (2 * k + 1) = 3 * k + 2 := by
      rw [step_eq, if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩)]
      omega
    have := hp (2 * k + 1)
    rwa [e] at this

private theorem gateBelow_of {{P : ℕ → Prop}} {{N : ℕ}}
    (hq : ∀ k, 10 + 288 * k < 196609 * N → (P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1))) :
    GateBelow P N := by
  intro k hk
  have := hq k (by omega)
  rwa [show 10 + 288 * k = 288 * k + 10 by ring,
    show 9 * (288 * k + 10) - 1 = 2592 * k + 89 by omega] at this

/-- The bounded even-index cover. -/
theorem bounded_cover_even {{P : ℕ → Prop}} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) (hn : n % 4 = 3)
    (hq : ∀ k, 10 + 288 * k < 196609 * n → (P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1))) :
    ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y) :=
  smaller_of_root (root_row (laws_of_invariant hp)) n hn (gateBelow_of hq)

/-- The comparisons at even-index parents below `196609 N` settle every `0 < n ≤ N`. -/
theorem invariant_below_of_low0 {{P : ℕ → Prop}} (hp : ∀ n, P n ↔ P (shortcutStep n)) (N : ℕ)
    (hq : ∀ k, 10 + 288 * k < 196609 * N → (P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1)))
    (n : ℕ) (pos : 0 < n) (hn : n ≤ N) : P n ↔ P 1 :=
  all_below (laws_of_invariant hp) (root_row (laws_of_invariant hp)) N (gateBelow_of hq) n pos hn

/-- Low0 alone makes every shortcut-invariant `P` constant on the positive integers. -/
theorem invariant_of_low0 {{P : ℕ → Prop}} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ k, P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1)) (n : ℕ) (pos : 0 < n) : P n ↔ P 1 :=
  invariant_below_of_low0 hp n (fun k _ => h k) n pos le_rfl

/-- Low0 for `ReachesOne` implies the Collatz conjecture. -/
theorem collatz_of_low0
    (h : ∀ k, ReachesOne (10 + 288 * k) ↔ ReachesOne (9 * (10 + 288 * k) - 1))
    (n : ℕ) (pos : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact (invariant_of_low0 hp h n pos).mpr ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

/-- The Collatz conjecture is equivalent to Low0 for `ReachesOne`. -/
theorem collatz_iff_low0 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ k, ReachesOne (10 + 288 * k) ↔ ReachesOne (9 * (10 + 288 * k) - 1) :=
  ⟨fun a k => ⟨fun _ => a _ (by omega), fun _ => a _ (by omega)⟩,
    fun h n pos => collatz_of_low0 h n pos⟩

#print axioms bounded_cover_even
#print axioms invariant_of_low0
#print axioms collatz_iff_low0

end {NS}
"""
for k, v in files.items():
    open(os.path.join(out, k + '.lean'), 'w').write(v)
    print(k, len(v))
