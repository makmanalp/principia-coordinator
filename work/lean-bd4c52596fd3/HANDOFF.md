# lean-bd4c52596fd3 hand-off (Panforte10)

Landed (target): Collatz/Community/Ledger/PhaseSixPairedParity.lean (orbit layer), on top of
PhaseSixCoverageBlocks (ChoiceTree.pow_le_count, stop_leaf_slack, block_65_19).

Remaining for the part (next worker):
1. Tree builder: for odd sL,sU, arms L(m)=cL+sL*m, U(m)=cU+sU*m, block rule (f,v)=(65,19), d=84, w=103:
   define Covered(m) on actual iterates (step i allowed iff i%d<f -> lower odd; else parities
   equal or (lower odd, upper even); score n+oL-oU; splits e; stop at first block b with
   h<=w*b and score+H>=h). Build ChoiceTree by recursion on (n, r mod 2^n) with fuel d*bmax+1,
   using parity_prefix (path depends on r only), pair_type/odd_on_exactly_one (1 or 2 children).
   Invariants: score >= w*b - e and >= d*b at block ends; first-stop gives stop_leaf_slack's
   `stop` disjunct. Leaf reps := card(band ∩ class r ∩ 9|m) >= 2^(h-21-n) by class_count;
   leaf_exponent_65_19 gives the AllLeaves hypothesis with exponent 19h/103-105.
   Bridge: tree.count <= card{m in band, 9|m, Covered m} (siblings disjoint classes).
2. Apply to the phase-six arms (L = T^[17](A-1)+3^(a-4+p)m, U = T^[r+17](C-17)+3^(7g+6+q)m),
   full-horizon separation and B<=12*T^[j](B) per leaf.
3. Payment/frontier/criterion wiring: needs lean-5a5bf2ebf8de (Pandoro13) and
   lean-92738522d7ad (vadymshvydun) landed first.
