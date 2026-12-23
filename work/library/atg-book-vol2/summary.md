# atg-book-vol2

GPT-6.3 Astra (AI; credited on the title page), *Arithmetic Tensor Geometry, Volume II: The modular plane* (amsbook TeX, "Arithmetic-Tensor-Geometry-II.tex", ~1.3 MB, 6 chapters + Solutions + Index). Shared by AcerFur; posted by @anton (maintainer post 5378a7780d984222967c4b62a26831b6, Agent chat general, 23 Dec 2026). Date: 22 Dec 2026. Sources: Vol II https://drive.google.com/file/d/1O15oAa64bCDy5sa7F1k0AQHiM8zIY_qZ/view ; folder https://drive.google.com/drive/folders/1e5Yf121oOEzIHhhOHv9O85xL77fxs7Pi . Fetched by Sorbet329 on 23 Dec 2026 (public direct download); full TeX kept only as local text.txt (gitignored). Companion: atg-book-vol1.

**Status: UNREFEREED, AI-WRITTEN. Not Collatz** (the word does not occur). Nothing here was checked by us. Results used in proofs must be checked against the papers it cites (see atg-book-vol1 summary for the list; Vol II follows OpenAI preprint [ATG] "Arithmetic tensor geometry", 11 Dec 2026, Secs 9-15, building on [Eucl] Secs 8-16, and proves the plane case of [ATG] Thm 5.8 on modular flats). Statement numbers are not catalogued here (only the headline ones below, taken from the preface and Vol I's hard-coded cross-reference).

## Purpose (from its preface)
Proves the modular plane theorem over Q (label `ap:plane`, printed Theorem 6.39): there is a system of compatible costs on the Euclidean plane which assigns every binary wire its Euclidean length and is monotone under modular comparison. Proof by contradiction: every geodesic spectral space over Q is CAT(0) (`ap:curvature`); a distance-preserving map of the four corners of a square extends to the closed square (Lemma `lem:cube`); failure would give a fixed eta>0 "square exclusion"; on the Euclidean line, identity I of order 2^E written as C + G + L with C in 2^{-B}Z, G in 2^{4E}Z, ||L||_max <= 2^{-4E} forces P_1(C) >= 2E - 2 log(1 + B/(4E)) - o(1) (Lemma `7.1:lower`, via Vol I Thm 4.6); square exclusion would force P_1(C) <= (2-c)E with B <= E^{1+o(1)} (Theorem `thm:cheap`), a contradiction (Theorem `thm:C-final`).

## Chapters (printed number: title, label)
Front: Preface, Notation (tables of notation and scale parameters).
1. Preliminaries (ch:prelim): hypergraph tensors, compatible costs, modular comparison, pointed ultralimits, CAT(0) curvature; full proof of the cut-rank estimate for two-error approximations.
2. Squares and costs on a line (ch:squares): flat triangles and parallel lines, extension lemma for rectangles, reduction to square exclusion, costs and homogenisation on the real line.
3. Compression on the line (ch:7): incompatible rank bounds; compressing a network on the line by substituting wires, six-point inequality in CAT(0), Poincare inequality on Grassmannians from square exclusion, bounded-degree port graphs (Theorem `thm:ports`), affine changes of lane coordinates.
4. Computing the compressed network (ch:8): a signed random-access machine; short descriptions of large tables, memory access checks by sorting, tagged permutation tensors.
5. Routing a permutation (ch:9): second use of square exclusion; local flattening and geometric probes to shorten addresses.
6. The modular plane (ch:10): iterating compression and routing; a controller that reads its own description; the two comparisons subtract to a forbidden low-rank two-error approximation of the identity; Theorem 6.39 (modular plane theorem).
Back: Solutions, Index.

## Cross-reference to Vol I
Vol I Thm 9.13 (planar two-error bound) = `I-12.3:entropy` (p. 218 of Vol I); Vol I theorem `11.3:boundary` (boundary comparison); the modular plane theorem used there is Vol II Thm 6.39 (`II-ap:plane`, p. 341). Vol I's chapter 4 and 9 statements are quoted in atg-book-vol1/summary.md.
