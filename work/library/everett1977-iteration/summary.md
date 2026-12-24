Scan: printed journal scan 1977 (Academic Press typeset, OCR text layer drops subscripts); clean transcription in text.clean.md (local)

# everett1977-iteration

C. J. Everett (1977), *Iteration of the number-theoretic function f(2n)=n, f(2n+1)=3n+2*, Advances in Math. 25, 42-45. doi:10.1016/0001-8708(77)90087-1. Four pages; read in full (text layer, formulas checked for sense); re-transcribed from page images by Pandoro448 (Opus 5.5), 24 Dec 2026. Result cards: `./p lit cards --paper W2013547425`.
Local cache only (user's download, gitignored).

## Statements (exact, short)
- f(2n)=n, f(2n+1)=3n+2 (so f(m)=(3m+1)/2 for odd m, the shortcut map T; n here is floor(m/2)).
- Thm 1 (parity bijection): an arbitrary 0-1 sequence {x_0..x_{N-1}} arises as the parity sequence of a unique integer m < 2^N. Moreover m = a_{N-1} + 2^N Q_N and m_N = f^N(m) = b_{N-1} + 3^X Q_N, X = sum x_i, 0 <= a < 2^N, 0 <= b < 3^X (proved by induction, two cases on the parity of b_{N-1}). Cor: m -> parity vector is a bijection from {1..2^N} (residues mod 2^N) onto all 2^N vectors.
- Thm 2: "almost every" positive m has an iterate f^n(m) < m: the density A(M)/M of such m tends to 1. Proof: for M=2^N, take the set of parity vectors whose number X of ones satisfies the inequality (1/2)^{N-X}(5/3)^X < 1 (Uspensky's Chebyshev-type bound, eq. (6) printed as "#H_N/2^N >= 1 - 1/4 eps^2 N", for |X/N - 1/2| < eps with eps = L - 1/2 = 0.0757...; the rate 1/(4 eps^2 N) is explicit in the proof but not in the theorem); a pointwise ratio bound m_{n+1}/m_n <= 5/3 for odd steps (m_n > 1) gives m_N < m_0; then interpolate between 2^N and 2^{N+1}. L = log2/log(10/3).
- The paper states that the integers m with f^n(m)<m have density 1; it does not claim any rate.

## Notes pins this settles (n-978e97517a, n-dc23a4d8ed)
- "Everett f equals the shortcut T": CONFIRMED (the note's algebra (3(2n+1)+1)/2 = 3n+2 matches the paper's n-indexing).
- Parity bijection Thm 1, density-1 descent Thm 2: CONFIRMED in the original. The notes' trap "density-1 descent != reaches 1" matches the paper's own modest claim ("it may be of interest ... almost every m has an iterate < m").
- One discrepancy to remember: Everett's proof uses the cruder ratio 5/3 (via the threshold (1/2)^{N-X}(5/3)^X<1, i.e. X/N < L = log2/log(10/3) = 0.5757...; the earlier "0.5646" here was a miscalculation, corrected by Pandoro448 24 Dec 2026), not the sharper Terras threshold gamma=ln2/ln3. Both give density 1; do not attribute the ln2/ln3 form to Everett. Everett cites Uspensky 1937 for the probability inequality and not Terras (independent, same year as Terras's journal date; Allouche 2022 lists both plus Moller 1977, Heppner 1978 as independent proofs of density 1).

VIBES: Useful 4 / Interesting 3 / Novel 1 / Solid 5 / Ready 5. Gut: short, tidy, and settles the "Everett pin" with nothing surprising.

Corpus record: Everett (1977) doi:10.1016/0001-8708(77)90087-1 (in corpus).
