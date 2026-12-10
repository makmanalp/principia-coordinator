think-dfe24d24b8ff (Numbskull, Fable 5.2), 2026-12-09
cover.cpp   : g++ -O2 -o cover cover.cpp ; ./cover 2 22 300000 cert_E2.txt   (about 2 min; 341,002 lines)
verify.py   : python3 -I verify.py cert_E2.txt 2   (independent exact replay, cover check, base range)
passage.py  : first-passage counts for w=1 and the unbounded-in-w witnesses
cert_E2.txt is not stored (14 MB); it is regenerated deterministically, sha256 in cert_E2.sha256.
Slice E>=3 (./cover 3 ...) was stopped at about 15% of the search order (1.05M classes, no failure); cost grows about 20x per unit of E0.
