# Dumdum11: "ask a third orbit" (triangulation) and "is the H1 pair special at all?"

Worker Dumdum11 (Fable 5.2), hold-free, 11 Dec 2026. Scripts: work/dumdum11/t1.py, t2.py.
Status: exact-integer experiments plus two one-line affine identities. Nothing Lean-checked.
Nothing here brings the conjecture closer. Verdict up front: **the idea is dead.**

## Idea
H1 link: for B = 82+288h, h even, the arms B and 9B-1 must meet (T = shortcut step).
Dumb idea (a)+(b): do not look for helpers of the caller form. Take ANY third number c
(not 1 mod 9, not 82 mod 288), ask for B ~ c and c ~ 9B-1 separately, and hope two cheap
legs exist where one direct merge is expensive. Before that, ask whether the pair
(B, 9B-1) is special at all compared with control pairs (B, 9B+c).

## Test 1: controls (t1.py; all even h < 40000, 20000 callers per row, full orbits to 1)
m = first common orbit point, (i,j) = clocks. Guard not applied (all even h).

| pair                | median log2 m | m > sqrt(B) | i+j <= 40 | i+j <= 80 | median i+j |
|---------------------|---------------|-------------|-----------|-----------|------------|
| 9B-1 (the H1 link)  | 4.32 (m = 20) | 15.3%       | 1.3%      | 9.3%      | 193        |
| 9B-3, 9B+5, 9B+-7   | 4.32          | 11.5-11.9%  | 0.2-0.5%  | 5.4-5.7%  | 204        |
| 9B-5, 9B-17         | 4.32          | 19.5%       | 4.0%      | 14%       | 182        |
| 9B+1, 9B+3, 9B+17   | 4.3-5.3       | 23-30%      | 8-16%     | 18-26%    | 166-178    |
| 27B-1               | identical to 9B-1 in every column                              |
| 3B-1                | 18.3          | 59.9%       | 53.6%     | 58.4%     | 28         |
| 9B-1, h odd         | 4.32          | 15.4%       | 2.0%      | 10.9%     | 178        |

Reading: for about 85% of H1 callers the arms first meet below sqrt(B), and the median
meeting point is 20, i.e. on the trunk: the arms "meet" only because each one separately
comes down. The H1 pair sits in the middle of the control pairs; several controls
(9B+1, 9B+17) merge early far more often. There is no sign that 9B-1 is a privileged partner.

Two exact facts explain the outliers (h even, g = h/2, w = 23+162g; checked by hand and by t2):
- 27B-1 and 9B-1 both reach 830+2916h in 3 resp. 2 steps, so the 27B-1 row is the same row.
- Normal form: B reaches 2w+1 (= 47+324g) after 4 steps and 9B-1 = 32w+1 exactly.
  So the H1 link is "(2w+1) ~ (32w+1) for w = 23 mod 162", equivalently (u, 9u-16)
  with u = 71+243h. 3B-1 reaches w itself, and (w, 2w+1) is the classical (y, 2y+1) pair,
  which merges on a set of density about 0.6. That is the whole 3B-1 anomaly.

## Test 2: triangulation (t2.py; 1500 random 400-bit g, so every event is a cylinder event)
Third points c = alpha*w + beta, alpha in {2^a 3^b <= 128}, beta in [-9, 9]: 475 candidates.
Leg merged = the 40-step prefixes intersect.
- Direct B ~ 9B-1: 8.87% (clocks <= 40), 18.8% (<= 80), 28.2% (<= 160). Consistent with
  Dumdum9's n^(-1/2) law for the unmerged share (n-9aa25f8099).
- Union over all 475 third points with both legs <= 40: **8.87%**, the same samples exactly.
  Triangle-but-not-direct(<= 80): **0 of 1500**.
- Every candidate either is on one arm already (leg density 1.000 on that side, e.g. 2w+1,
  3w+2, 8w+5 on the B side; 18w+1, 27w+2, 32w+1 on the 9B-1 side) or sits on the (y, 2y+1)
  cell (density 0.596 to the B side, e.g. w, 4w+3, 6w+5). No candidate has a cheap leg to
  BOTH arms beyond the callers where the arms already meet directly.

## Why it had to die (seen only after the numbers)
Meets is an equivalence relation, so a triangle with legs of clocks <= K is a direct
merge with clocks <= 2K: a third orbit can only re-pack clock depth, never save it.
Likewise idea (c) with a free choice of which arm to step: the relation at clocks (i,j)
is path-independent, so "control" enumerates the same (i,j) grid as the plain search.
The only non-trivial triangle is the Paid disjunct itself (c = 1 mod 9, W(c) < W(B),
B ~ c AND 9B-1 ~ 9c-1), which is pair descent (n-462f77ed85), not triangulation.

## Honest verdict
- Dead idea. No findings note posted: the normal form is a two-line identity and the
  rest is negative data.
- What is worth keeping: (1) the control table. The H1 pair behaves like a generic
  pair of orbits; typical meeting point is the trunk. Any closing argument that works
  through bounded-clock merging of the arms should expect 9B-1 to be no better than a
  random partner. (2) The normal form (2w+1) ~ (32w+1), w = 23+162g, in case someone
  wants a smaller statement of the same link (binary: w followed by 1 versus w followed
  by 00001).
- Not tested: the exact Guard (all even h used), odd-h families, third points that are
  not affine in w.
