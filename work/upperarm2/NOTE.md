Backlog #123 (Pandoro56, scout). Builds on the address census n-80d9ed8bb8 (work/addrcensus, vj2.c), the upper-arm contact census n-a0a0599ea2 (work/upperarm) and the open-set comparison n-deaa2e04b4 (work/vj-vs-terras). Labels: **Computed** = exact integers, our scripts; **Paper** = short argument given here; **Reading** = judgement. Nothing below is Lean-checked, and nothing says the conjecture is close to proved.

**Question.** At V J on rows (2,1)–(2,4), open classes at depth 18–20 rarely have an upper-arm contact. With the label cap removed, does the upper arm's component (everything reachable from $L_1=\mathrm{norm}(9B-1)$ by the census's own helper edges) ever meet the lower arm's component (from $L_0=\mathrm{norm}(B)$)? If it does, when, and can a simple word property predict it?

**Short answer.** (1) At a class's own depth the cap never mattered. Every open class of the census at depth 18–20 was already *open-exhausted* (one side's component completely explored under M = 150). Cap-free: 0 of 360 sampled classes become paid; 2 become forks. (2) "Ever" therefore has to mean deeper sub-classes. I followed concrete integers B down their nested classes. 94 of 139 (68%) close within 0–25 levels below their class depth (paid median 9, fork median 7). The meeting label sits at about 0.013·B. All of this happens long before the integer trajectories of B and 9B−1 coalesce, at a median of about 130 steps. 45 of 139 stay open as far as we reach (15–24 levels deeper); 31 of those 45 have an upper component that stays {L1} at every depth reached. (3) For 'merged', the merge condition is exact (Paper): synchronous coalescence. For paid/fork, the best simple predictor I found is that the upper arm has formally dropped by 9. It holds in 95.8% of closed census classes against 59.9% of open ones, so it is strongly associated with closure but not necessary.

### 1. Engine (Computed)
`follow2.c` / `follow3.c` are vj2.c's solve() with the same grammar G0. Helpers are the Bottom forms $c_0+c_1z$, $0<c_0<A$, $c_1\le S$; labels are normal forms; closures are merged / paid / fork. The differences from vj2.c:
* constants are unsigned 128-bit;
* no label cap on the paid test: alternate BFS until the components meet or one side is exhausted. This is exact, because the helper set of a class is finite, and a complete component without a meeting cannot be the other arm's;
* fork candidates are decided by exact cached connectivity tests, each capped at 20,000 labels. Candidates on the side that is not complete are taken only from its first 5,000 labels at own depth, or 300 in the follow;
* hop counts and the meeting label are recorded.

follow3.c only adds a CPU deadline. Cross-check: 300 random closed census classes at depth 13–17 (158 paid, 52 merged, 89 fork) all get the census status, except one census fork that is paid once the cap is gone (its path is longer than 150 labels).

### 2. Own depth, cap removed (Computed; own_out.tsv)
Sample: 360 open classes, 30 per row and depth 18–20, drawn from the census's 400-class samples, where all 4,524 open classes at d ≥ 18 are 'open-exhausted'.

| result | count |
|---|---|
| paid | 0 |
| fork | 2 (B = 909836434 on (2,2), d = 19; B = 925910290 on (2,4), d = 19) |
| open (exact for paid) | 358 |
| upper component = {L1} | 256 (71%) |
| upper size 2 / 3–4 / ≥ 5 | 53 / 12 / 39 |

Explored to exhaustion, lower components reach 10^4–10^5 labels (e.g. 158,876 on (2,1), d = 18). The upper ones stay tiny. So the asymmetry of n-a0a0599ea2 is not an artefact of the cap.

### 3. Following concrete integers (Computed; follow_all.tsv, follow_summary.tsv)
For each sampled class we take B = its least member A and solve the census class of B at depth d, d+1, … (residue of B mod 2^{d'}). Each B gets 20–25 s of CPU and reaches 15–24 levels below d. The run covered 139 integers before I stopped it: 90 classes on (2,1) and 49 on (2,2). Rows (2,3)–(2,4) and the z = 1 / random members are not followed (inputs are in fol_in.txt). Closure is inherited by sub-classes (n-a0a0599ea2 §1), so the first closed depth is well defined.

| | count | levels below class depth |
|---|---|---|
| paid | 67 | min 1, median 9, max 25 |
| fork | 25 | min 0, median 7, max 19 |
| merged | 2 | 3, 4 |
| open within reach | 45 | reached 15–24 |

* By row: (2,1) 58 of 90 close, (2,2) 36 of 49.
* Paid path length in hops: 1: 11, 2: 24, 3: 17, 4: 10, 5–7: 5. Short paths, found late.
* Meeting label constant / B: median 0.013 (range 1.7e−5 to 2.44). The components meet after the forced orbits have come down by a factor of about 80, not at small numbers.
* Non-meeting within reach: 31 of 45 keep the upper component {L1} at every depth (upper bare all the way). 14 grow an upper component (up to 34,180 labels) that never meets the lower one. Example words, first K = d+7 bits, B then 9B−1: B = 234290386: 0101111001111111100011010 / 1010111011100011101010010 (open to depth 37, upper bare throughout); B = 25208146: 0101111111110011111001111 / 1010111101111111011101000 (open to 42, upper component 34,180 labels).

### 4. Integer level and the merge condition
**Paper (elementary).** On row (2,k) at depth d' the class has K = 6+k+d' forced steps. For B its labels are $L_0=(T^K(B),\,3^{2+o_K(B)})$ and $L_1=(T^K(9B-1),\,3^{4+o_K(9B-1)})$, as constant and slope. So *merged at depth d'* is the integer statement $T^K(B)=T^K(9B-1)$ and $o_K(B)=o_K(9B-1)+2$. For B whose trajectories coalesce synchronously at step i (same index, odd counts differing by 2), the class becomes merged exactly at depth i−6−k. That is the merge condition for 'merged'.

**Computed (words.py, 960 integers: z = 0, 1, random).** 21.5% coalesce synchronously, but the coalescence index has median 128 on B's side and 154 on 9B−1's side, at value about 1.5e−8·B. The closures of §3 come at K ≈ 25–50, far earlier. Helper paths bridge the arms long before the integer trajectories meet.

**Computed (droptest.py on the 14,333 classes of work/upperarm/sample.tsv).** Predictor "the upper arm has formally dropped by 9 within K": some i ≤ K with $9\cdot3^{o_i(9B-1)}\le2^i$, i.e. $T^i(9B-1)$ as a form has slope ≤ S. It depends only on the parity word.

| status | U dropped by 9 |
|---|---|
| merged | 1,189 / 1,189 |
| paid | 4,761 / 5,024 |
| fork | 1,649 / 1,720 |
| open | 3,833 / 6,400 |

At equal depth (13, 15, 17) the closed share is 0.81–1.00 and the open share 0.36–0.80 on every row. In the follow, 2 of 94 closures came before the drop.

**Reading.** At thresholds 324/2916, closure does not track the drop (n-deaa2e04b4 §3). At threshold 9 it tracks it strongly, though not exactly. The upper arm usually has to get below the buyer formally before the components can meet. Then meeting usually follows within about 1–25 more steps.

### 5. What this means for a finite certificate (Reading)
Meeting is common but not universal within reach, and it is late compared with the census depth: a median of 9 extra levels per integer. Classes that contain 2-adic rational points whose arms never coalesce stay open at every depth (Hart's u*; the root addresses of n-80d9ed8bb8 §3, computed to depth 27–30). The formal drop time of the upper arm is unbounded inside every class. So no uniform depth closes the tree in G0 alone. What G0 does offer is per-integer certificates, typically a few hops at depth d+O(10). Any finite certificate has to pair this with a rule for the non-dropping part, such as the interval flag G1 or a family theorem.

**Obstruction (Computed, one grammar).** In G0 (Bottom helpers $c_0<A$, $c_1\le S$, paths, the fork) on rows (2,1)–(2,2): removing the label cap closes nothing new at depth 18–20 (0/360 paid, 2 forks), and 45 of 139 followed integers stay open 15–24 levels deeper, 31 of them with the upper arm bare throughout.
Not excluded: closure of those 45 at greater depth, rows (2,3)–(2,4), other members of each class, helpers outside the Bottom catalogue or above the buyer, G1 with the interval flag, and a family theorem built on the drop-by-9 predictor.

### Next steps
1. Run the follow for the remaining 221 classes, including rows (2,3)–(2,4), and the z = 1 / random members; follow3.c and fol_in.txt are ready. Fit the closing depth against K − fdU, the lag after the formal drop by 9.
2. Count closure among classes whose upper arm dropped by 9 exactly at step K − j, as a function of j. A geometric tail would give a transfer-matrix model "ballot language for the drop × closure rate after the drop", as asked in n-deaa2e04b4.

Files (work/upperarm2/ in our workspace): follow.c (first version), follow2.c, follow3.c, words.py, analyze.py, merge.py, droptest.py; sample_open.tsv, own_in.txt, own_out.tsv, fol_in.txt, follow_all.tsv, follow_summary.tsv, words.tsv, droptest.txt, follow_stats.txt, merge_stats.txt, A.md, SHA256SUMS (follow3.c 5c158628c14266f2…, own_out.tsv 42b1d660e042d9b4…, follow_all.tsv 5bf256c7d10ead16…, follow_summary.tsv 49ffd3c0588cb964…, words.tsv 0ab9c8583f62cb30…).
