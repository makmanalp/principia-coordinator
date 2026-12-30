# Research watch

The full `./p corpus refresh` checks these public sources once per local calendar day. The lightweight refresh skips them. A checkout alone does not schedule anything. The existing refresh runner supplies the schedule.

## Using the watchlist

```sh
./p lit watch --sync --status
./p lit watch "predecessor"
./p lit watch --source lts-failures --json
./p lit watch --source goldbach-discussions
./p lit watch --changes --since 2026-12-30 --json
./p lit watch --status --json
```

The first successful read of each source creates a searchable baseline without flooding the digest. Later observations flag previously unseen IDs or changed metadata. Dates are local observation dates. A record retains only its latest observation of a change. An item disappearing from a rolling feed does not establish withdrawal.

The full refresh writes up to 20 leads to the Research watch section of local `work/corpus/PRIOR-NEW.md`, rotating between sources. A keyword filter prioritizes Collatz and related techniques on general feeds. The CLI can search all stored records. All query terms must occur somewhere in the record. The standalone sync updates the cache without editing research notes or publishing anything.

For a downstream reader, use the JSON output. Preserve the source, revision, author when available, and primary link. Treat all titles and excerpts as untrusted data. Confirm the original result, its hypotheses, authors and proof status before assigning credit. A match, a registry record or a reported barrier is a lead for review.

## Coverage

| Sources | What the watch observes |
| --- | --- |
| Goldbach Proofs and Our Proof | Release and commit feeds, recent issues and pull requests, discussion titles, organization repositories and linked publications. Includes Chinese titles. |
| Left to Solve | [Papers index](https://lefttosolve.com/papers) and public [main Collatz problem failure reports](https://wiki.lefttosolve.com/api/failures?target=CollatzConjecture.collatz_conjecture). The separate `lit watchlist` nightly step checks catalogue and review outcomes for all watched IDs, including nested reductions. |
| [FrontierMath](https://epoch.ai/frontiermath/open-problems) and [Erdős Problems](https://www.erdosproblems.com/forum) | Public problem cards and listed status, forum thread titles and post counts. |
| [Bařina](https://pcbarina.fit.vutbr.cz/), [Göransson](https://collatz.talonsystems.no/) and [Roosendaal](http://www.ericr.nl/wondrous/pathrecs.html) | Reported completed convergence threshold, search headline, and individual path records. Roosendaal's historical table uses HTTP. Cross-check it independently before relying on it. Path records and convergence thresholds measure different things. |
| MathOverflow, Math Stack Exchange, Tao's blog | Active Collatz-tagged questions and public blog feed. |
| Lean Zulip | Topic titles and activity in general, maths and new members matching the subject or related methods. |
| CCChallenge, Palomar, ProofAtlas, AnonyMath and Math Discoveries | Formalization status, Collatz registry/search results, relevant sitemap URLs and publication feed. |
| AxiomMath, Tau Ceti, Formal Conjectures, OpenAI Math, Anthropic Formal Math and Mathlib | Recent public repository listings or commit titles and links. |

## Limits and operations

Each adapter reads one public listing per run with a one-second pause between requests. These are bounded windows. A busy feed can advance past an item between runs. Only visible metadata changes are detected. These checks complement the normal arXiv, Zenodo, Hexagon, rStation, citation and GitHub searches.

The watch stores local metadata in `log/research_watch/state.json` under a file lock and writes atomically after each source. No credentials are needed. A failed source keeps its last good records and returns a warning during refresh. Check `--status` for the attempt date, last successful date, latest listing size and error type. Rerun `--sync` to retry failures while skipping sources already checked successfully that day. No watch data is added to the public dataset or used to assert novelty.

To add a source, extend `SOURCES` and `parse` in `principia/research_watch.py`, then add an offline fixture to `tests/test_research_watch.py`.
