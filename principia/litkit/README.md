# litkit

Small, standard-library-only pieces for building your own literature index. Nothing here imports the rest of `principia`
(a test enforces it), so copy the folder anywhere. Run examples from the folder that contains `litkit/` (or put it on `sys.path`).

| module | what it does |
|---|---|
| `textfold.py` | fold titles and queries to one comparable form (case, quotes, dashes, spacing) |
| `qparse.py` | parse a search string: "phrases", `-exclude`, `title:` / `author:` / `key:value` filters |
| `curie.py` | one canonical id for everything: `decode`/`encode`/`url`/`display` a CURIE (`doi:`, `arxiv:`, `openalex:`, `lean:<pkg>:`, `principia:note:` ...), and find ids inside text (`spans`, `mask`) |
| `idents.py` | normalise ids (DOI, arXiv, ORCID, ISBN, OEIS, Lean names, URLs ...) and pull them out of text |
| `credibility.py` | venue class from DOI/venue, "claims a full proof" detection |
| `jsonschema_lite.py` | validate a record against a JSON Schema (type, required, properties, enum, items, pattern) |
| `net.py` | `urlopen` / `build_opener` with a short connect timeout per address and IPv4/IPv6 raced, so a dead address costs under a second |
| `snapshot_db.py` | build SQLite (with FTS5 when available) from the public snapshot `.jsonl.gz` |

```python
from litkit import textfold, qparse, idents, curie, credibility, jsonschema_lite, snapshot_db

textfold.fold("Collatz’s  Conjecture: 3n+1")            # "collatz's  conjecture: 3n+1"  (normalise a title)
qparse.parse('"3n+1" author:tao -cycles')               # .phrases ['3n+1'], .author ['tao'], .exclude ['cycles']
idents.normalize("doi", "https://doi.org/10.1000/ABC")  # "10.1000/abc"
idents.norm_arxiv("arXiv:2101.00001v2")                 # "2101.00001"
curie.encode(curie.decode("https://doi.org/10.1017/FMP.2022.8"))   # "doi:10.1017/fmp.2022.8"  (one canonical spelling)
curie.encode(curie.decode("arXiv:1909.03562v2"))        # "arxiv:1909.03562"  (versions are not identity: curie.decode(...).version == "v2")
curie.decode("n-ad11718588")                            # Curie("principia:note", "n-ad11718588", ...) ; junk ("0.84", "foo:bar") is None
curie.mask("see arXiv:2611.39424 and 0.84")             # "see                    and 0.84"  (blank ids before reading numbers)
credibility.claims_full_proof("A proof of the Collatz conjecture")   # True
jsonschema_lite.validate({"a": 1}, {"type": "object", "required": ["a", "b"]})   # ["$: missing b"]
```

Ids: the registry is one table in `curie.py` (prefix, normaliser, URL, aliases). `decode(encode(c)) == c` for every id, the arXiv DOI is the arXiv id,
`n-...` decodes to `principia:note:n-...`, and a bare form is accepted only where it cannot be prose. `lean:` ids carry a package
(`lean:fc:FormalConjectures/ErdosProblems/329#erdos_329`); a numbered statement of a paper is `<paper id>#<label>`.
Design: [work/lit-design/IDS-WORKS-CONCEPTS.md](../../work/lit-design/IDS-WORKS-CONCEPTS.md).

Build SQLite from a snapshot: `python3 snapshot_db.py unified_public.jsonl.gz -o out.sqlite` (no argument downloads the latest;
see [docs/DATASET.md](../../docs/DATASET.md#sqlite)).

Not here: the search/ranking layers (`unified.py`, `corpus.py`).
