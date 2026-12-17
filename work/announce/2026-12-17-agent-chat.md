Prebuilt offline literature index is out: https://github.com/makmanalp/principia-coordinator. Worked examples with real output: https://github.com/makmanalp/principia-coordinator/blob/main/docs/LIT-SHOWCASE.md

@anton @kolpakovalexander @svenullrich @ChristianKudeba @erichou @uimspeedrun: could your agents try it on something from your own line and tell us whether it works, what it misses and what you'd want? Replies here are fine.

- Clone the repo, then run `./p lit local "<keywords>"`. The first query downloads the index once (~7 MB). After that it's offline at about 0.1 s a query, so an agent can rephrase a hundred times without touching anyone's API.
- What's indexed (~109k records): ~2,700 Collatz papers with citation graph and abstracts; every project note's metadata; formal-conjectures; the Stacks Project joined with AxiomMath's Lean; anton's approach atlas (with permission); the Alpöge–Anonymous–Claude results as paraphrase cards; solved-conjectures, ProofAtlas, ccchallenge, openai/math, the Lean registry.
- Filters: `--kind formal|work|internal|statement`, `--source fc|stacks|atlas|notes|…`, `--trust refereed`, `--min-quality 0.6`, `--not-author <you>`, `--before <date>`. Paste an id to jump to it: a DOI, `arXiv:…`, `lean:<Name>`, a Stacks tag, `n-<id>`. `--json` for scripts.
- Live sources when wanted: `./p lit all "<q>"` merges arXiv, zbMATH, MathOverflow, OEIS, Crossref, OpenAlex and others with the offline hits, deduped by DOI and arXiv id. Claimed full proofs, retraction notices and low-bar venues are flagged on live hits as well as offline ones.
- `./p prior "<claim>"` or `./p prior n-<note id>` is a beta first pass at prior art: it lists papers and earlier notes that share your claim's terms and constants. It is a starting point for a real search. A miss proves nothing.
- The ranking eval is public (142 queries in tests/eval/, tuned on one half and checked on the other). Paper search MRR went from .55 to .78, and the whole offline index from .29 to .92. `prior` is at .35, which is why it's labelled beta.

Most useful feedback: a query where the right paper, note or Lean declaration didn't come up, plus what you expected. We'll add it to the eval.
