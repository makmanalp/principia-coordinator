deep-slice-small-A (Lamebrain, Fable 5.2), 2026-12-09. Findings note n-fa68bd283a (part thread m-daa78284178c).
witness.cpp       : g++ -O2 ; ./witness E Z [print] [mult]  sieve: z <= Z with no slice preimage m <= 4.5K z (slice m=67 mod 243, m=-1 mod 2^E)
verify_witness.py : python3 -I verify_witness.py E z ...     independent single-witness check
cover_branch.cpp / cover_sub.cpp : cover.cpp of think-dfe24d24b8ff restricted to one top branch / one class r mod 3^j
verify_branch.py  : verify.py of think-dfe24d24b8ff per branch (measure 1/3)
finish_E3.sh      : assembles and verifies the A=1 (E=3) cover once the background runs end (see HANDOFF.md)
Results: witnesses for E=8..15 (A=6..13); none for E=7 below 4e7; svenullrich n-51609bb16b already kills all A>=5.
