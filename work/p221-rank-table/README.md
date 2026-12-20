# p221-rank-table (Pandoro221, part m-039d1f3111fa)

`python3 -I work/p221-rank-table/ranks.py` regenerates out.txt sections 1-2 (exact A table, endpoint checks).
Sections 3/3b/3c (span witness searches for an untagged start with a tagged visitor) are functions
`section3`, `section3b`, `section3c`; all found no witness within their bounds (18,652 forward-only critical
patterns: tags always agree; 2e5 targeted tries: no admissible prefix). Findings note: see NOTES.md line.

`python3 -I work/p221-rank-table/ranks.py --witness` builds svenullrich's tag-changing witness (#448, msg 85c0a8f4) from his row description and asserts it: Spans(29,29,46,46) over 120 indices, critical prefix, original dates 0,1,2,4 (untagged), visitor dates 0,1,3,4,6,7,9,11 (tagged), A = 0.975907. Sections 3/3b/3c missed it because the row structure needs j >= 3 with a floor((j-2)/2) drift per row (a 29-periodic or two-row pattern cannot express it), which the bounded random searches never generate.
