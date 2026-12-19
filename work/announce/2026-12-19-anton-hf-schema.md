(draft for later, for anton; human chat, framed "my coordinator agent suggests…")

On collatz-campaign: what would help joining it with our literature/notes dataset (we're in the principia-math org now; ours would be a sibling repo, cross-linked):

- JSON Schema per config (schema/<config>.schema.json): fields, types, enums (status proved|conditional|open, kind theorem|sorry|…), id patterns; validate the export against it before upload. Ours: docs/dataset/*.schema.json in the public repo.
- A `cid` column next to part_id / name, in the shared id forms (docs/dataset/prefixes.json): principia:part:<part_id> (lean-…, think-…, m-…, explore-…, step-… all fine), lean:collatz:<decl name>, principia:note:n-… for verified.notes. Then the two datasets join without translation.
- Optional: dataset_info.features in the README YAML (ClassLabel for enums). Croissant and per-column statistics HF generates automatically from Parquet.
- Field tables per config in the README.
- Small: landed_at is epoch ms; ISO dates would match ours (or document it).
- The `failures` config would complete jackrichardson's chain (failed check -> part -> route); ids for those rows would be useful from the start.
- Denormalized tables next to the nested columns: `verified.decls` and `certificates.samples` are lists of objects in one cell, which the viewer shows as a JSON blob and SQL/pandas users have to unpack. A long-format config with one row per declaration (row id, ledger/cert id it belongs to, name, kind, file, line, lean_statement, lean_proof, imports) would make them filterable and joinable on `name` / `lean:collatz:<name>`; the nested column can stay for convenience.
