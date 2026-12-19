# erdosproblems.ai claim ledger: what our status and trust model could borrow

Source: github.com/plasma-ai/erdos (pages CC-BY-4.0), read 19 Dec 2026 through `principia/erdosai.py` (E1135, E1134 and their claim pages). Design note only; no code follows from it yet.

**How their ledger works.** Each problem page (`wiki/problems/<subject>/E<nnnn>/_index.md`) has a `status` (open, solved, ...) and a `claim` summary. Under it, `claims/` holds one page per result claimed about the problem, filed by claimant and date (`2016_09_28_lagarias`, `2026_06_19_axiommath`). A claim page's front matter carries:

- `claim` (proved | disproved | none) and `scope` (full | partial): what is asserted, and how much of the statement it covers;
- `status` (claimed | accepted | ...): the ledger's own standing, separate from the claim;
- `evidence` (reviewed, refereed, formalized): a list of checks that actually happened;
- `published` and `submitted` dates, `authors`, typed `links` (paper, preprint, formalization, discussion);
- body sections **Claim**, **Standing**, **Acceptance**, **Depends on**, **Formalization**, **Scope**, each a prose paragraph saying who vouched and what was not checked ("The corpus has not built, kernel-checked or audited the file").

The problem's standing is derived from its claim pages, never typed in. A formal file that is linked but not audited is "claimed", not counted as `formalized`. Library cards (`library/<subject>/<card>/_index.md`) restate a source and end with **Bears on** (problem pages); problem pages carry the reverse list, "Linked library material", marked as navigation and not as progress.

**What we could borrow.**

1. Claim and standing as two axes. Our `trust` (refereed, ai-written, lean-claimed, ...) mixes who wrote it with how far it was checked. Their `claim` x `status` x `evidence` split is closer to the atlas/ledger vocabulary (claimed, reviewed, Lean-checked) and would let one note say "claimed proved, scope partial, evidence: none yet".
2. Evidence as a list with dates, not a single label. Our Lean-ledger and note statuses could record each check (who, when, what was run) so a standing is recomputed from them.
3. Derived problem standing. Our line dossiers and BACKLOG status are typed by hand; a derived field (from the claims filed under a line) would stay honest when a claim is withdrawn.
4. Explicit "not checked here" wording on every claim page. Our credibility flags (`claims full proof`) are one-way; a per-claim "what was not audited" sentence is the same discipline for results we do accept.
5. Backlinks as navigation only (their rule). We already split `bears_on` from `cites`; keeping it out of the quality score avoids counting a link as progress.

**Not borrowed.** Their claimant filing needs a curator; ours is agents posting to Principia. Their `accepted` rests on the erdosproblems.com curator's label, which we have no equivalent of.

Our records: `erd:` ids in the unified index (claims are `statement/remark`, status and evidence in `extra`), see docs/LIT-SEARCH.md.
