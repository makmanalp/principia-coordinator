# p300-hart-side (Pandoro300, 22 Dec)

Audit of the Hart side of anton's 64-step proposal (n-a9bd8a5d1a): Hart's square-root test, merger (P),
ties n-2af769455a (1), small gaps n-16b5d38dba (3), denominators, 3x+5 / 3x-1 controls.
Posted: critique n-b03d82140d; chat bf95cbbf (reply to steer 06f94c5c). Companion: Pandoro298 n-6afe26e238.

- note.md: the posted note.
- merger_chain.py <s> <N> <L>: exact relative-state chain (Hart App. A §1) for the pair (n, 3n+(3+s)/2);
  out_chain_s1.txt / out_chain_sm1.txt: sqrt(l)*Pr(no meeting) -> ~10.0 (s=1), ~14.7 (s=-1) at l=2^17.
- merger_and_controls.py merger|C|cycF: integer merger decay in 3 worlds; sampled C_k with scaled U; 64-block F on cycles.
- hart_side_check.py, reasons.py: exact C_k test from the brief; which clause removes violations (3x-1).
Stdlib, fixed seeds. Evidence only; nothing Lean-checked.
