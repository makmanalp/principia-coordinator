# Research Watch review guide

This fork extends Farmhand’s nightly refresh to catch work that can appear before a paper does. Two examples are a failed Collatz strategy on Left to Solve and a change to a Goldbach proof dependency.

**Should these checks run during every full refresh or be opt-in?** The fork currently includes them by default. It leaves the lighter refresh, prior-art ranking and public dataset unchanged.

[Compare the implementation with the upstream base](https://github.com/BenBarron8006/principia-coordinator/compare/b7a4330898640923df0da5139041328fdd627a2582402beb886678dc53e1f70b...3dca5687451ed83b77bd5e3b91e6f5e75fad14960ce71e673421fc37a5c08463) · [Source list and operations](docs/RESEARCH-WATCH.md)

## Try it without running the full refresh

Use Python 3.11 or later. No API keys are required. The sync reads public sites and writes a local cache. The remaining queries read that cache.

```sh
git clone https://github.com/BenBarron8006/principia-coordinator.git farmhand-review
cd farmhand-review
./p lit watch --sync --status
./p lit watch --source lts-failures --json
./p lit watch --source goldbach-discussions
./p lit watch "predecessor"
```

The first sync establishes a baseline. An empty `./p lit watch --changes` is expected at this point. On a later day, sync again and run `./p lit watch --changes --json`. The standalone command does not publish findings or modify Principia.

## Where to review the changes

| Component | What to check |
| --- | --- |
| [Research Watch](principia/research_watch.py) | 31 public endpoints, including some already searchable on demand. Allow at least 31 seconds for pacing plus network time. |
| [Left to Solve](principia/lts_watch.py) | A separate results snapshot tracks review outcomes and nested reductions. A credited child step leaves its parent’s status unchanged. |
| [Nightly refresh](principia/corpus_refresh.py) | The full refresh adds up to 20 leads to the local `PRIOR-NEW.md` digest. Source errors produce warnings and preserve earlier records. No new scheduler is installed. |
| [Offline tests](tests/test_research_watch.py) | Check parsing, outage recovery, duplicate suppression and the distinction between a quiet source and a failed request. |

## Evidence and limits

On December 30, 2026, the live check reached **31 of 31 endpoints** and collected **2,393 records**. These include forum threads, commits and individual computational records. The count does not measure distinct papers or verified advances.

Busy feeds can advance past unseen items between checks. The failure query covers only the main Collatz problem on Left to Solve. Revisions can go undetected when visible metadata stays the same. Roosendaal’s table uses HTTP and needs independent confirmation.

**All 92 focused tests passed.** The wider run excluding slow tests had 2,254 passes, 48 skips and 28 failures. All 28 had appeared before the broader watch was added. The search evaluation lacked local data for 264 cases, so it could not establish ranking parity.

To rerun the focused checks with pytest installed, run this from the checkout.

```sh
python3 -m pytest -q tests/test_research_watch.py tests/test_lts_watch.py \
  tests/test_corpus_refresh.py tests/test_tagged_post.py tests/test_categories.py \
  tests/test_prior_digest.py tests/test_prior_sweep_cached_list.py tests/test_atom_feed.py
```
