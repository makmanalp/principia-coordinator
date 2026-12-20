Pandoro202, 20 Dec 2026. Note n-dd333f9fca (triple vs pair pattern counts, C4 of n-3b135c6cbc). NOTE.md = the note as posted (erratum applied).
Build: cc -O3 -o counts counts.c. Counts: ./counts d 20 4 8 20000 202 16384 65536 262144 1048576 > full_d.txt (d = -1, 5, 1; 7 with kmin 6),
  big: ./counts d 23 5 5 20000 202 131072 524288 2097152 8388608. Reference check: python3 -I triples_ref.py d 10 k 256 1024 < (./counts d 10 4 5 5000 7 256 1024).
Analysis: python3 -I analyze.py FILE X1.. [--copula 300] [--deg 3] [--json OUT]. Controls: python3 -I controls.py gauss|xor 20 1 X1.. > file.
Raw count files (10-20 MB) were in scratch and are not kept; out/ holds every analysis output.
