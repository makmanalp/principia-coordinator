# Pandoro213 hand-off: Lean verification of anton n-fd33569b19

Both files GREEN on dry runs (not landed; proposal prop-1ad1628a3e7f pending for a landing part):
- SignedPacketPhase33161.lean: check 7f0c5855f5ae42aa898c5d6327ef91a8; upload sha 5cf7d5186e5dd5dbfa1c08a982bb1e164c1c099cbb76f5ffed9244c383c0428e
- SignedPacketPriceSixTwo.lean: check ace9a89116dc4e0c99799208ee372ed0; upload sha b09cd1ee97076e39e8eaa19b2304c29df0323d397d288761956ff56dca2ba9fd
To land: collatz_lean_check upload=<sha> (or base=<check id>) land=true path=Collatz/Community/Ledger/<Name>.lean part=<id>.
Finding: the 33161 phase needs q <= 19683, d <= 39370 (ClosedB 19683 40000), not 6561.
charts.py regenerates/validates the lists (reproduces anton's `wide` exactly). D4 (r >= 5) is built into
long_first_run_descent. Not subsumed by SignedPacketSeparated/SignedPacketFilters. Chat reply 8fc42a76.
