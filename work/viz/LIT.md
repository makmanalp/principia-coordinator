# Visualisation and conceptualisation scan (Dingus32, 13 Dec 2026, brief)

Scope: what pictures exist for Collatz and for proof structure, what to borrow, what to avoid. Sources: `./p lit all` (3 queries, n=4..5),
two web fetches (ProofAtlas post, yozh.org), one web search. Labels: **Fetched** = read this run; **Memory** = recalled, not re-fetched.
Nothing here is mathematics of ours. Nothing here says the conjecture is close to proved.

## What exists

| Picture | Source | What it shows | Use for us |
|---|---|---|---|
| Collatz graph / inverse (predecessor) tree | Wirsching LNM 1681 ch. "Analysis of the Collatz graph" (zbl:0892.11002, **Memory** + lit hit); Lagarias surveys; Conrow 2010, Diedrich 2023, Owada 2025 (lit hits, unrefereed) | Integers as nodes, n -> T(n); the tree of predecessors of 1, with 3-adic/2-adic counting of predecessors | Wrong tree for us. Our tree is a tree of *residue classes of a parameter* (t mod 2^d), not of integers. Say so explicitly, or readers will assume the orbit tree. |
| Parity-vector / 2-adic tree (Terras, Everett, Lagarias 1985; Bernstein 1994 zbl:0803.11019) | **Memory** + lit hits | The first d parities of n depend only on n mod 2^d; the stopping-time density argument is a binary class tree where classes "stop" | The closest ancestor of our picture: a binary class tree where a class is settled once enough digits are known. Borrow: the depth axis = digits known; the settled mass per depth as a curve. Terras's tree closes in density only, never to zero: the same warning anton gives ("a vanishing fraction can hide a permanent miss"). |
| Collatz fractal (yozh.org 2012) | **Fetched** | A smooth extension C(z) = (2 + 7z - (2+5z)cos(pi z))/4 iterated on the complex plane, coloured by escape time | Avoid. It depends on an arbitrary choice of extension, "black" only means "not yet escaped", and it shows no proof route. Decorative. |
| "3n+1 Machine" orbit explorer (Frohman 2026, Zenodo), "3-adic stained glass" (Harada 2026) | lit hits, unrefereed, not read | Interactive orbit and stopping-time explorers, Voronoi art of inverse maps | Orbit explorers teach the map, not a proof strategy. Borrow only the "type a number, watch exact arithmetic" interaction. |
| Tao, "Almost all orbits..." (arXiv:1909.03562; blog post 10 Sep 2019) | search hit; figures from **Memory** (two figures: triangles in a lattice used in the renewal argument for Syracuse random variables) | A geometric picture of where a bad event can sit, so the reader sees why it is rare | Borrow the genre: one schematic per key inequality, drawn to show *where the loss is*. No data dashboards. |
| ProofAtlas research-program post (moiseevigor.github.io, 11 Oct 2026) | **Fetched** | Shared proof DAG + concept map + synchronized article/Lean views + timeline; status words compiled / partial / conditional / unformalized / not established | Borrow: (1) each status has a definition and a reason; (2) every diagram lists what it omits; (3) layout is a choice, not a mathematical invariant; (4) "complete declaration coverage is not complete formalization"; (5) never merge counts from different snapshots. |
| ProofAtlas route pages (proofatlas.ai, lit `pa` hits) | lit hit | Route status such as "held in reserve", "narrowed route", archived certificates | Borrow the idea that a route has a status separate from its lemmas. |
| Lean blueprint dependency graphs (PFR, FLT projects), ProofTool sequent viewers (Libal 2014) | **Memory** + lit hit | Nodes = statements, colour = stated / proved / formalized | Good for "what depends on what". Bad for intuition: a DAG of 700 files explains nothing. We use it only as a three-node chain cartoon. |
| Explorable explanations (Victor 2011; Case; Hinsen 2025 "Explorable explorable explanations", doi:10.59350/j1ceq-d8x52) | **Memory** + lit hit | Reader changes a parameter and the claim's consequence updates in place | The main form to borrow: each section has one control tied to one idea, with exact arithmetic run in the page. |

## Borrow
1. One idea per picture, one control per idea (explorable-explanation rule).
2. Exact arithmetic in the page (BigInt) for anything the reader can vary, so the picture is a replay and not an illustration.
3. A provenance tag on every picture: Lean-landed / computed (exact, not Lean) / sampled / toy. (ProofAtlas: status with definition and reason.)
4. "What this picture omits" under every picture.
5. Depth axis = binary digits of the parameter known (Terras tradition), with the open count R_d as the main curve.
6. Draw the losing case next to the winning case (ray 40 closes; ray 29's fixed list does not, yet), with the same axes.

## Avoid
1. Orbit-tree and fractal pictures: they are about integers, we work with residue classes of a parameter, and they suggest structure that proves nothing.
2. Percent-covered headlines. A 99.99% covered tree can hide a permanent open branch (ray 40 with 31 helpers, branch X = 31).
3. A single "progress to Collatz" bar. No landed theorem gives a coverage number for the residual (H1 dossier).
4. Merging counts from different helper lists or different snapshots into one curve.
5. Dependency-graph hairballs of Lean files.
6. Colour as the only carrier of status (use shape or label as well).

## Gaps found (pictures nobody seems to have drawn)
- A class tree read as a branching process, with the live-children census (0/1/2) as the offspring distribution. Standard in probability, not seen for Collatz certificates.
- Price versus size on one logarithmic ruler with fee classes as offsets.
- An induction chain drawn against a "waterline" at the buyer's price (non-monotone chains are legal).
