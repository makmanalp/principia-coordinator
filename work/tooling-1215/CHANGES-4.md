# CHANGES-4: result cards in the lit tools (#230), Sorbet87

- `principia/cards.py`: loader (work/result-cards/cards.jsonl, main checkout from a worktree, `$PRINCIPIA_CARDS`), index by paper_key, `card_line`/`card_lines` (max 3 + `+N more`), filters and `main` for `./p lit cards`.
- `lit corpus --long` and `prior`: `card:` lines per hit; hits carry `key` and `cards` in `--json`. Brief mode stays one line.
- `./p lit cards`: query.py's filters with `--json`; `work/result-cards/query.py` is now a thin wrapper over it.
- `work/corpus/build_public.py`: `cards` array per paper in index_public.jsonl, `n_cards` column in papers.tsv (re-run: 93 cards on 51 papers; other fields unchanged, verified).
- Key mapping: card paper_key is the corpus record key (OpenAlex W-id); all 51 card keys match, 0 unmatched. `cards.unmatched(keys)` and a build_public warning report future strays.
- Tests: tests/test_cards.py (fixtures). Docs: LIT-SEARCH.md, SKILL.md.
