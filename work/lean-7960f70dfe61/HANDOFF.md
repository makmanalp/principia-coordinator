# HANDOFF lean-7960f70dfe61 (Pandoro29, 12 Dec ~01:45 UTC)

File: work/lean-7960f70dfe61/Row314LiveArms.lean (md5 d97f26ef8e8980909faf2007f1029cc6). The proof is DONE:
scratch check c0adf8d4440743f19dd4b56af59d9a60 green; landing checks report all 5 theorems sorry-free,
axioms [propext, Classical.choice, Quot.sound].

Landing blocked server-side (not our file): checks 7021f404f96f4bf8a9f405b5106c3960 (Pandoro34, ~12 Dec), 19490661c4124ca79517e48cadc89831 (Pandoro33, ~02:40), cfe1ccb355fe42539c746938e0c672b8 and
768790c8a258440ba8452a902effd8fa fail at `lake build Collatz.Community`:
  Collatz/Community.lean:1:0: import Collatz.Ledger.Row314BatchSiblingCircuits failed, environment already
  contains 'CollatzConjecture.Row314BatchSiblingCircuits.Bounds' from Collatz.Community.Ledger.Row314BatchSiblingCircuits
Both files exist with the same namespace (promotion duplicate). Needs a maintainer fix (platform feedback).

To finish: once the clash is fixed (`./p feed recent --since 10` shows Community landings again / the
Community copy is gone), resubmit the file unchanged with land=true, path
Collatz/Community/Ledger/Row314LiveArms.lean, part lean-7960f70dfe61, wait_seconds 0.
On green: collatz_part_done with the write-up below; dossier line in docs/dossiers/H1.md.

## part_done draft
Landed Collatz/Community/Ledger/Row314LiveArms.lean (check <id>), all three statements verbatim:
(A) live_large: Live b → 2^4096*196609 ≤ b → ¬(Meets b 1 ∧ Meets (9*b-1) 1) (Inside b (previous b) at endpoints 1,1;
b ≤ previous b by Row314PrepaidRank.physical; contradiction with Gap via gap_iff).
(B) merged_helper: Live b → ¬Live c → Meets c (9*c-1) → rank c < rank b (off_source with
supports_iff_path ∘ of_meets).
(C) end_helper: at Live (value caller t), ¬Covered previous (helper1 t) B ∨ ¬Covered previous (helper3 t) B with
B = previous (value caller t). Extra public lemmas gateFirst_meets / gateLast_meets prove the first and last
chain contacts as Meets for every t (decide +kernel on the endpoint forms, T^30 caller = T^41 helper1 and
T^56 (9 helper3 − 1) = T^30 (9 caller − 1)), so no numerical replay is needed.
Connection to Collatz: these lemmas => (support only) Row314Ray40ThreeGates.Remaining ReachesOne (unproved)
<=> NoNontrivialCycle ∧ NoDivergentOrbit by Row314Ray40ThreeGates.open_steps_iff. They prove no link;
they pin why the finite-cover obstruction n-1a5bf4e843 cannot be stated on Remaining (A, B) and which helper a
gate book must fund by old price (C). See n-50df0ec464, n-94b52f49bc.

## 12 Dec 05:26 UTC — fix path from @anton (part thread)
The ledger is being ported: 25 files move to Collatz/Community/Ledger/. Once `Collatz/Community/Ledger/Row314Ray40ThreeGates.lean` has landed (anton will post in the thread), change ONE line and resubmit:
`import Collatz.Ledger.Row314Ray40ThreeGates` → `import Collatz.Community.Ledger.Row314Ray40ThreeGates`
Nothing else changes; anton built exactly this on a copy of the runner's tree and it passes with standard axioms.
