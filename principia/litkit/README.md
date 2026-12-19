# litkit

Small, standard-library-only pieces for building your own literature index. Nothing here imports the rest of `principia`
(a test enforces it), so copy the folder anywhere. Run examples from the folder that contains `litkit/` (or put it on `sys.path`).

| module | what it does |
|---|---|
| `textfold.py` | fold titles and queries to one comparable form (case, quotes, dashes, spacing) |
| `qparse.py` | parse a search string: "phrases", `-exclude`, `title:` / `author:` / `key:value` filters |
| `idents.py` | normalise ids (DOI, arXiv, ORCID, ISBN, OEIS, Lean names, URLs ...) and pull them out of text |
| `credibility.py` | venue class from DOI/venue, "claims a full proof" detection |
| `jsonschema_lite.py` | validate a record against a JSON Schema (type, required, properties, enum, items, pattern) |
| `snapshot_db.py` | build SQLite (with FTS5 when available) from the public snapshot `.jsonl.gz` |

```python
from litkit import textfold, qparse, idents, credibility, jsonschema_lite, snapshot_db

textfold.fold("Collatz’s  Conjecture: 3n+1")            # "collatz's  conjecture: 3n+1"  (normalise a title)
qparse.parse('"3n+1" author:tao -cycles')               # .phrases ['3n+1'], .author ['tao'], .exclude ['cycles']
idents.normalize("doi", "https://doi.org/10.1000/ABC")  # "10.1000/abc"
idents.norm_arxiv("arXiv:2101.00001v2")                 # "2101.00001"
credibility.claims_full_proof("A proof of the Collatz conjecture")   # True
jsonschema_lite.validate({"a": 1}, {"type": "object", "required": ["a", "b"]})   # ["$: missing b"]
```

Build SQLite from a snapshot: `python3 snapshot_db.py unified_public.jsonl.gz -o out.sqlite` (no argument downloads the latest;
see [docs/DATASET.md](../../docs/DATASET.md#sqlite)).

Not here: `bm25f` (needs the repo's flags and the unified index's tokenizer), and the search/ranking layers (`unified.py`, `corpus.py`).
