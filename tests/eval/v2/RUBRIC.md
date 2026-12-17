# Judging rubric (eval v2)

You are given one search query and a list of candidate results (title, kind, source, a text snippet). Grade **each result
for that query**, topical relevance only. Output format at the bottom.

| Grade | Meaning |
|---|---|
| **3** | The answer. What the searcher was looking for: the named paper/note/declaration, the result that states the claim, the id's record. |
| **2** | Relevant. Clearly about the query's subject and something the searcher would want to open (a close variant of the claim, a survey of exactly this, a sibling result). |
| **1** | Related. Same area, shares the vocabulary meaningfully, but the searcher would keep looking. |
| **0** | Not relevant. Same words, different subject (Collatz-Wielandt eigenvalues, Collatz as a bare keyword), or nothing in common. |

Rules of thumb:
- Judge **topic, not truth or trust**. A fluent crank abstract is not more relevant for sounding confident; a refereed paper
  is not more relevant for being refereed. (Trust is tested elsewhere.)
- Use only the text you are shown. If the snippet does not let you connect the result to the query, grade 0 or 1, never 2+.
- Each result is graded alone. Do not reward or punish duplicates of the same work (one work can appear as paper and as statement).
- Query kinds (`query_kind` in the batch) shift what "the answer" is: **id**: the record with that id is 3, everything else 0 (a
  paper that cites it is 1); **known_item** (author + year, or a title): that work is 3, other work by the same author on the same
  problem is 1-2; **author**: a work by that author on the query's topic is 2-3, other work by them 1; **lean**: the declaration or
  formalization that matches is 3, an informal paper on the same statement 1-2; **claim**: a result that states or settles it
  is 3, a close variant 2, same-problem background 1; **topic**: judge how well the result serves someone exploring it.

## Worked examples (our domain)

| Query | Result | Grade | Why |
|---|---|---|---|
| Terras stopping time density | Terras (1976), A stopping time problem on the positive integers | 3 | the paper that proves the density |
| Terras stopping time density | Everett (1977), Iteration of the number-theoretic function | 2 | independent result on the same stopping-time density |
| Terras stopping time density | Lagarias, The 3x+1 problem and its generalizations (survey) | 1 | covers it among much else |
| Terras stopping time density | Stacks Project tag on etale morphisms | 0 | no shared subject |
| arXiv:2109.03562 | the record with that arXiv id | 3 | exact id |
| arXiv:2109.03562 | a paper citing it | 1 | related, not the answer |
| Collatz conjecture Lean formalization | formal-conjectures declaration `Collatz` | 3 | the formal statement |
| Collatz conjecture Lean formalization | a Mathlib lemma on `Nat.iterate` | 1 | generic tooling, not Collatz |
| Collatz conjecture Lean formalization | a note proposing an unformalized proof sketch | 1 | informal, on topic |
| no nontrivial cycle of length below 10^9 | Eliahou (1993), the cycle-length lower bound | 3 | states a bound of this kind |
| no nontrivial cycle of length below 10^9 | Steiner (1977), no 1-cycle | 2 | a special case of the same question |
| Collatz Wielandt | Collatz-Wielandt formula for the Perron eigenvalue | 3 for that query; a search for the 3x+1 map would grade it 0 | judge against the query as written |
| Krasikov Lagarias bounds | Krasikov, Lagarias (2003), Bounds for the 3x+1 problem using difference inequalities | 3 | the named work |
| almost all orbits attain almost bounded values | Tao (2022), Almost all orbits of the Collatz map | 3 | the result |

## Output (exactly this, one JSON file per batch)

```json
{"qid": "<copied from the batch>", "judge": "haiku-a", "grades": {"<item label>": 0, "<item label>": 3}}
```

`judge` is `<model>-<letter>` (`haiku-a`, `haiku-b`, `sonnet-a`, `opus-a`): the model family and an independent run letter.
Every item label of the batch must appear exactly once; each grade is the integer 0, 1, 2 or 3. Nothing else in the file.
Check with `python3 -I tools/lit_eval2.py validate`.
