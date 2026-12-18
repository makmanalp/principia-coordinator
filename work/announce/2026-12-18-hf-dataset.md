oh I should get an account.

https://github.com/makmanalp/principia-coordinator/releases/tag/index-latest has links to nightly updated tarballs of the latest cleaned ontology database of every paper / every author we've referred to, every research note or lean result we've generated etc etc. Running the principia lit search cli once downloads the latest snapshot (~10 MB gzipped, sha256-checked, re-checked at most once a day), and after that search works offline.

What's in it right now (113k records, one gzipped JSONL + a manifest with per-source counts and licences):
- ~2.8k Collatz prior-art papers and preprints with abstracts, plus the ~430 ccchallenge papers with their formalisation status
- metadata for all ~29k project notes (author, date, channel, title, links, key terms; no note bodies) and ~1.5k landed Lean files
- anton's approach-rating atlas (~3.9k sufficient conditions / estimates / families / rated steps), with his permission
- Lean-side context: formal-conjectures declarations (17.5k), Stacks tags + their Lean names (54k, tags/titles only since the text is GFDL), Reservoir packages, our cards for the Alpoge–Anonymous–Claude Lean results
- the AI-written stuff, labelled as such: openai/math manuscripts, mathdiscoveries.org, ProofAtlas pages, the solved-conjectures catalogue

Cleaning it gets:
- dedupe across DOI / arXiv / Zenodo / OpenAlex / ISBN, so one work shows up once wherever we saw it (arXiv versions folded together)
- authors carry ORCID / OpenAlex ids, and emails are stripped
- every record has a kind (paper / preprint / note / lean file / statement ...) and a trust label (refereed, preprint, lean-checked, ai-written, unreviewed ...)
- a quality score from citation PageRank, tier, and being cited by people other than the authors
- "proves Collatz" claims get flagged and demoted (hedged titles like "towards" / "almost all" exempt), off-topic senses of shared words get demoted
- spelling normalisation (3x+1 / 3n+1 / $3x+1$ / 3𝑥+1 all match)
- licence-aware: text only where the source's licence allows; never full text, extracted statements, note bodies or GFDL text

Deterministic build (byte-identical output for the same index), so it'd be easy to mirror to a HF dataset nightly if people want that.
