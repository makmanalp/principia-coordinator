"""unified_hf: the public snapshot as a Hugging Face dataset folder, prepared locally (#344). Nothing is uploaded.

  ./p lit index --export-hf OUTDIR [--from-snapshot FILE]

OUTDIR/README.md     dataset card: YAML front matter (pretty_name, license other + per-config notes, configs with data_files,
                     dataset_info features per config, task_categories, tags) + a generated table of configs + the body of
                     docs/DATASET.md (links made absolute), so the datasheet is written once
OUTDIR/data/<source>.jsonl   one config per source, one record per line, the same record shape as the snapshot
OUTDIR/croissant.json        MLCommons Croissant 1.0 (schema.org Dataset JSON-LD): a FileObject + RecordSet per config

Records come from the snapshot file (--from-snapshot) or straight from the local index (the same records export() writes);
each is checked against docs/dataset/record.schema.json first and scan()'s policy applies to the snapshot either way.
Source-specific fields stay nested (`extra`, `signals`, `ids` are struct columns per config): docs/DATASET.md, "Extra
fields in the Hugging Face configs". Per config, a field seen with mixed scalar types is declared with the wider one
(int + float -> float64, anything + string -> string) and its values are cast, so every row matches the declared features.
"""
import hashlib
import json
import re
import time
from pathlib import Path

from principia import index_release, paths, unified_export as X, unified_tables as T

REPO_URL = "https://github.com/" + X.REPO
DOC = paths.ROOT / "docs" / "DATASET.md"
NAME = "principia-collatz-unified-index"
PRETTY = "Principia Collatz knowledge graph"
HF_REPO = index_release.HF_REPO
KG_URL = index_release.KG_URL
LICENSE_NAME = "mixed-per-source"  # HF requires ^[a-z0-9-.]+$; the per-source licences are in the card's table
TOP = X.RECORD_KEYS  # column order
TABLE_COLUMNS = {  # the works and concepts configs (docs/dataset/works.schema.json, concepts.schema.json)
    "works": ("id", "title", "authors", "date", "ids", "members", "n_members"),
    "concepts": ("id", "label", "kind", "aliases", "status", "status_note", "asof", "value", "canonical", "lean", "constants",
                 "exact_match", "broader", "related", "not", "status_src", "sources", "project_terms", "rosetta"),
}

# one paragraph per config that needs more than the table row (printed under the configs table when the config is present)
CONFIG_NOTES = {
    "fringe": ("Papers one citation hop from the Collatz literature or from seed papers of a neighbouring line; metadata and "
               "abstracts only; ranked below core in search; each row says what it hangs off and why "
               "(`extra.fringe_of`: the core papers or seeds it links to, `extra.fringe_reason`: cited-by-core, cites-core, "
               "seed-neighbour, retagged). `extra.tier` is `fringe` on every row; every other config is core."),
}


# ---------------------------------------------------------------------- feature inference
def _scalar(v):
    if isinstance(v, bool):
        return "bool"
    if isinstance(v, int):
        return "int64"
    if isinstance(v, float):
        return "float64"
    return "string"


def infer(v):
    """A value -> feature node: 'string'|'int64'|'float64'|'bool', ('list', node) or ('struct', {name: node})."""
    if isinstance(v, dict):
        return ("struct", {k: infer(x) for k, x in v.items() if x is not None})
    if isinstance(v, list):
        node = None
        for x in v:
            if x is not None:
                node = merge(node, infer(x))
        return ("list", node or "string")
    return _scalar(v)


def merge(a, b):
    if a is None or a == b:
        return b
    if b is None:
        return a
    if isinstance(a, tuple) and isinstance(b, tuple) and a[0] == b[0]:
        if a[0] == "list":
            return ("list", merge(a[1], b[1]))
        keys = dict(a[1])
        for k, n in b[1].items():
            keys[k] = merge(keys.get(k), n)
        return ("struct", keys)
    if {a, b} == {"int64", "float64"}:
        return "float64"
    return "string"  # mixed scalar types, or a struct/list vs a scalar: the cell becomes text


def cast(v, node):
    """v made to fit node (the declared feature)."""
    if v is None:
        return None
    if node == "string":
        if isinstance(v, (dict, list)):
            return json.dumps(v, ensure_ascii=False, sort_keys=True)
        return str(v).lower() if isinstance(v, bool) else str(v)
    if node == "float64":
        return float(v)
    if isinstance(node, tuple) and node[0] == "list":
        return [cast(x, node[1]) for x in v]
    if isinstance(node, tuple) and node[0] == "struct":
        return {k: cast(x, node[1][k]) for k, x in v.items() if k in node[1] and x is not None}
    return v


def features(records, columns=TOP):
    """{column: node} for one config, columns in `columns` order (TOP for records; a table passes its own, see TABLE_COLUMNS)."""
    seen = {}
    for r in records:
        for k, v in r.items():
            seen[k] = merge(seen.get(k), infer(v))
    return {k: seen[k] for k in columns if k in seen}


_JSON_SCALARS = {"string": "string", "integer": "int64", "number": "float64", "boolean": "bool"}


def _schema_scalar(t: object) -> str:
    """A JSON Schema `type` (name or list of names) -> 'string'|'int64'|'float64'|'bool'; mixed types become text."""
    names = {t} if isinstance(t, str) else set(t) if isinstance(t, list) else set()
    if not names <= set(_JSON_SCALARS):
        return "string"
    got = {_JSON_SCALARS[n] for n in names}
    if got == {"int64", "float64"}:
        return "float64"
    return got.pop() if len(got) == 1 else "string"


def schema_node(prop: dict, seen: object = None, prune: bool = True) -> object:
    """One JSON Schema property -> feature node (the schema is the single source of the columns and their types).

    string -> string, integer -> int64, number -> float64, boolean -> bool, array -> ('list', items), object with `properties`
    -> ('struct', ...), an enum stays a plain string (see docs/DATASET.md, "Feature types"). `seen` is the node inferred from
    this config's data: it widens a scalar the data outgrew (int64 seen under a number column), keeps the keys of a struct the
    data uses (prune: a struct the rows use lists only the keys they use; one no row uses is declared in full) and types the parts the
    schema leaves free (an object without `properties`, a property without `type`)."""
    t = prop.get("type")
    seen_struct = seen[1] if isinstance(seen, tuple) and seen[0] == "struct" else {}
    if t == "array":
        items = prop.get("items") or {}
        return ("list", schema_node(items, seen[1] if isinstance(seen, tuple) and seen[0] == "list" else None, prune))
    if t == "object":
        props = prop.get("properties")
        if not props:
            return seen if isinstance(seen, tuple) and seen[0] == "struct" and seen[1] else "string"
        keys = {k: schema_node(v, seen_struct.get(k), prune) for k, v in props.items() if not (prune and seen_struct) or k in seen_struct}
        keys.update({k: n for k, n in seen_struct.items() if k not in props})  # data the schema doesn't name: keep it
        return ("struct", keys) if keys else "string"
    node = _schema_scalar(t) if t else "string"
    return merge(node, seen) if isinstance(seen, str) and t else node


def schema_features(schema: dict, records: list, columns: tuple = TOP) -> dict:
    """{column: node} for one config, generated from its JSON Schema (docs/dataset/*.schema.json) at run time.

    Columns: `columns` first (the established order), then any other schema property, so a field added to the schema appears
    here with no edit in this module; each is declared on every config, whether or not its rows use it."""
    props = schema.get("properties", {})
    seen = features(records, tuple(props))
    order = [c for c in columns if c in props] + [c for c in props if c not in columns]
    return {c: schema_node(props[c], seen.get(c), prune=True) for c in order}


def _sorted_node(node):
    if isinstance(node, tuple) and node[0] == "struct":
        return ("struct", {k: _sorted_node(node[1][k]) for k in sorted(node[1])})
    if isinstance(node, tuple):
        return ("list", _sorted_node(node[1]))
    return node


# ---------------------------------------------------------------------- YAML (the subset the card needs)
def _q(s):
    return json.dumps(str(s), ensure_ascii=False)  # a JSON string is a valid YAML double-quoted scalar


def _feature_yaml(name, node, ind):
    pad = " " * ind
    out = [f"{pad}- name: {name}"]
    if isinstance(node, str):
        out.append(f"{pad}  dtype: {node}")
    elif node[0] == "list" and isinstance(node[1], str):
        out.append(f"{pad}  list: {node[1]}")
    elif node[0] == "list" and node[1][0] == "struct":
        out.append(f"{pad}  list:")
        for k, n in node[1][1].items():
            out += _feature_yaml(k, n, ind + 2)
    elif node[0] == "list":  # list of lists: not in our data; declared as text
        out.append(f"{pad}  dtype: string")
    else:
        out.append(f"{pad}  struct:")
        for k, n in node[1].items():
            out += _feature_yaml(k, n, ind + 2)
    return out


def size_category(n):
    for hi, cat in ((1_000, "n<1K"), (10_000, "1K<n<10K"), (100_000, "10K<n<100K"), (1_000_000, "100K<n<1M")):
        if n < hi:
            return cat
    return "1M<n<10M"


def front_matter(configs, man):
    """configs: {source: (features, n_rows, nbytes)} -> the card's YAML header (without the --- lines)."""
    total = sum(c[1] for c in configs.values())
    y = [f"pretty_name: {_q(PRETTY)}", "license: other", f"license_name: {LICENSE_NAME}",
         f"license_link: {_q(REPO_URL + '/blob/main/docs/DATASET.md#sources')}",
         "language:", "- en", "size_categories:", f"- {size_category(total)}",
         "task_categories:", "- text-retrieval", "task_ids:", "- document-retrieval",
         "tags:"] + [f"- {t}" for t in ("mathematics", "collatz", "bibliography", "scholarly-metadata", "citation-graph",
                                         "lean", "formal-mathematics", "knowledge-graph")]
    y.append("configs:")
    default = "corpus" if "corpus" in configs else next(iter(configs), None)
    for src in configs:
        y += [f"- config_name: {src}", "  data_files:", "  - split: train", f"    path: data/{src}.jsonl"]
        if src == default:
            y.append("  default: true")
    y.append("dataset_info:")
    for src, (feats, n, nbytes) in configs.items():
        y += [f"- config_name: {src}", "  features:"]
        for k, node in feats.items():
            y += _feature_yaml(k, node, 2)
        y += ["  splits:", "  - name: train", f"    num_bytes: {nbytes}", f"    num_examples: {n}"]
    return "\n".join(y) + "\n"


# ---------------------------------------------------------------------- card body
def _abs_links(md):
    """Relative markdown links of docs/DATASET.md -> absolute GitHub URLs (the card lives elsewhere)."""
    def fix(m):
        target = m.group(2)
        if re.match(r"^(?:[a-z]+:|#)", target):
            return m.group(0)
        path, _, frag = target.partition("#")
        parts = []
        for p in ("docs/" + path).split("/"):
            if p == "..":
                parts and parts.pop()
            elif p not in ("", "."):
                parts.append(p)
        return f"{m.group(1)}({REPO_URL}/blob/main/{'/'.join(parts)}{'#' + frag if frag else ''})"
    return re.sub(r"(\[[^\]]*\])\(([^)\s]+)\)", fix, md)


def enums(schema: dict, path: str = "") -> list[tuple[str, list]]:
    """[(column path, allowed values)] for every enum in a JSON Schema, nested ones as `links[].rel`."""
    out = []
    if "enum" in schema:
        out.append((path, list(schema["enum"])))
    for k, v in schema.get("properties", {}).items():
        out += enums(v, f"{path}.{k}" if path else k)
    if isinstance(schema.get("items"), dict):
        out += enums(schema["items"], path + "[]")
    return out


def schema_section(configs: dict) -> str:
    """The card's links to each config's JSON Schema and the prefix table, the allowed values of every enum column
    (the features keep them as plain strings), and where Croissant and column statistics come from."""
    blob = f"{REPO_URL}/blob/main/docs/dataset/"
    names = {"works": "works.schema.json", "concepts": "concepts.schema.json"}
    rows = ["| config | JSON Schema |", "|---|---|"]
    for src in configs:
        rows.append(f"| `{src}` | [{names.get(src, 'record.schema.json')}]({blob}{names.get(src, 'record.schema.json')}) |")
    enum_lines = []
    for fn in ("record", "works", "concepts"):
        for path, vals in enums(json.loads((paths.ROOT / "docs" / "dataset" / f"{fn}.schema.json").read_text("utf-8"))):
            enum_lines.append(f"- `{path}` ({fn}): " + ", ".join(f"`{v}`" for v in vals))
    return ("## Schemas, columns and metadata\n\n"
            "The `dataset_info.features` in this card's header are generated from the JSON Schemas below when the folder is "
            "built (string, int64, float64, bool; lists; nested objects as structs), so the schemas stay the single source. "
            f"Identifier prefixes (`cid`, link targets): [prefixes.json]({blob}prefixes.json).\n\n" + "\n".join(rows) + "\n\n"
            "Enumerated columns are plain strings in the features (a `class_label` would fail the whole load on a value the "
            "card has not listed yet, and the Hub viewer already shows a histogram for a low-cardinality string column). "
            "Allowed values:\n\n" + "\n".join(enum_lines) + "\n\n"
            "Croissant metadata and per-column statistics are also generated by Hugging Face from the viewer (its "
            "`/croissant` endpoint and the Statistics tab); `croissant.json` here is the same metadata from our side.\n\n")


def card(configs, man):
    rows = ["| config | records | licence | content shipped |", "|---|---|---|---|"]
    for src, (_, n, _b) in configs.items():
        lic = X.LICENCES.get(src) or X.TABLE_LICENCES.get(src, {})
        rows.append(f"| `{src}` | {n} | {lic.get('licence', '')} | {lic.get('content', '')} |")
    built = (man or {}).get("built_at", "")[:10]
    ver, rel = (man or {}).get("version"), (man or {}).get("release")
    vline = (f"**Version {ver}**" + (f" · release [{rel}]({REPO_URL}/releases/tag/{rel}) (never overwritten)" if rel else "")
             + (f" · built {built}" if built else "") + f" · latest: [{X.TAG}]({REPO_URL}/releases/tag/{X.TAG})\n\n") if ver else ""
    body = DOC.read_text(encoding="utf-8") if DOC.is_file() else ""
    body = re.sub(r"\A# [^\n]*\n", "", body)  # its own title: the card has one
    cut = body.find("\n## Sources")  # DATASET.md's opening (what it is, why, get it) leads the card
    top, rest = (body[:cut], body[cut:]) if cut >= 0 else ("", body)
    notes = "".join(f"**`{src}`**: {txt}\n\n" for src, txt in CONFIG_NOTES.items() if src in configs)
    configs_md = ("\n\n## Configs\n\nOne config per source; each row is one record of the snapshot, in the shape of "
                  f"[record.schema.json]({REPO_URL}/blob/main/docs/dataset/record.schema.json).\n\n" + "\n".join(rows) + "\n\n"
                  + notes
                  + schema_section(configs) + "Attribution for third-party sources is in `unified_public.manifest.json` and in the Sources "
                  f"table below. The rest of this card is [docs/DATASET.md]({REPO_URL}/blob/main/docs/DATASET.md) from the repository.\n")
    return f"# {PRETTY}\n\n{vline}" + _abs_links(top.strip("\n")) + configs_md + _abs_links(rest)


# ---------------------------------------------------------------------- Croissant
_CR_TYPES = {"string": "sc:Text", "int64": "sc:Integer", "float64": "sc:Float", "bool": "sc:Boolean"}
CR_CONTEXT = {
    "@language": "en", "@vocab": "https://schema.org/", "sc": "https://schema.org/", "cr": "http://mlcommons.org/croissant/",
    "rai": "http://mlcommons.org/croissant/RAI/", "dct": "http://purl.org/dc/terms/",
    "citeAs": "cr:citeAs", "column": "cr:column", "conformsTo": "dct:conformsTo", "data": {"@id": "cr:data", "@type": "@json"},
    "dataType": {"@id": "cr:dataType", "@type": "@vocab"}, "examples": {"@id": "cr:examples", "@type": "@json"},
    "extract": "cr:extract", "field": "cr:field", "fileProperty": "cr:fileProperty", "fileObject": "cr:fileObject",
    "fileSet": "cr:fileSet", "format": "cr:format", "includes": "cr:includes", "isLiveDataset": "cr:isLiveDataset",
    "jsonPath": "cr:jsonPath", "key": "cr:key", "md5": "cr:md5", "parentField": "cr:parentField", "path": "cr:path",
    "recordSet": "cr:recordSet", "references": "cr:references", "regex": "cr:regex", "repeated": "cr:repeated",
    "replace": "cr:replace", "separator": "cr:separator", "source": "cr:source", "subField": "cr:subField",
    "transform": "cr:transform"}


def _cr_field(fid, name, node, fobj, path):
    """One cr:Field; path: JSON path from the row (['extra', 'tier'])."""
    f = {"@type": "cr:Field", "@id": fid, "name": name}
    repeated = isinstance(node, tuple) and node[0] == "list"
    inner = node[1] if repeated else node
    src = {"fileObject": {"@id": fobj}, "extract": {"column": path[0]}}
    if len(path) > 1:
        src["transform"] = {"jsonPath": ".".join(path[1:])}
    if isinstance(inner, tuple) and inner[0] == "struct":
        f["subField"] = [_cr_field(f"{fid}/{k}", k, n, fobj, path + [k]) for k, n in inner[1].items()]
    else:
        f["dataType"] = "sc:URL" if name == "url" and not repeated else _CR_TYPES.get(inner, "sc:Text")
        f["source"] = src
    if repeated:
        f["repeated"] = True
    return f


def croissant(configs, files, man):
    lic_urls = ["https://creativecommons.org/licenses/by/4.0/", "https://www.apache.org/licenses/LICENSE-2.0",
                "https://opensource.org/license/mit"]
    dist, rsets = [], []
    for src, (feats, n, _b) in configs.items():
        fo = f"{src}-jsonl"
        dist.append({"@type": "cr:FileObject", "@id": fo, "name": fo, "contentUrl": f"data/{src}.jsonl",
                     "encodingFormat": "application/jsonlines", "sha256": files[src]})
        lic = X.LICENCES.get(src) or X.TABLE_LICENCES.get(src, {})
        rsets.append({"@type": "cr:RecordSet", "@id": src, "name": src,
                      "description": f"{n} records from source `{src}`. Licence: {lic.get('licence', '')}. "
                                     f"Content: {lic.get('content', '')}.",
                      "key": {"@id": f"{src}/id"},
                      "field": [_cr_field(f"{src}/{k}", k, node, fo, [k]) for k, node in feats.items()]})
    built = (man or {}).get("built_at") or time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    return {"@context": CR_CONTEXT, "@type": "sc:Dataset", "name": NAME, "conformsTo": "http://mlcommons.org/croissant/1.0",
            "description": "Metadata (and licence-permitted text) of the papers, theorem statements, Lean declarations, "
                           "project notes and memos indexed by the Principia Collatz coordinator: deduplicated by strong "
                           "identifiers, typed (kind, subkind, trust), with citation-based quality signals and red flags. "
                           "Datasheet: " + REPO_URL + "/blob/main/docs/DATASET.md",
            "url": f"{REPO_URL}/releases/tag/{X.TAG}", "sameAs": REPO_URL + "/blob/main/docs/DATASET.md",
            "license": lic_urls, "creator": {"@type": "sc:Organization", "name": "Principia Collatz coordinator",
                                             "url": REPO_URL},
            "datePublished": built[:10], "version": (man or {}).get("version") or built,
            "keywords": ["Collatz conjecture", "mathematics literature", "Lean", "citation graph", "bibliographic metadata"],
            "isLiveDataset": True, "citeAs": f"Principia Collatz coordinator, unified literature index ({built[:10]}), {REPO_URL}",
            "distribution": dist, "recordSet": rsets}


# ---------------------------------------------------------------------- export
def export_hf(outdir, snapshot=None, index=None, log=X.say):
    """Write the HF folder -> {source: rows}. Refuses (ValueError) when a record fails the schema or the policy scan."""
    t0 = time.time()
    out = Path(outdir)
    man = None
    if snapshot:
        problems = X.scan(snapshot)
        if problems:
            raise ValueError(f"export-hf refused: {len(problems)} policy violations in {snapshot}, e.g. {problems[:3]}")
        mp = X.manifest_path(snapshot)
        man = json.loads(mp.read_text()) if mp.is_file() else None
        recs = X.read_records(snapshot)
    else:
        recs = X.iter_public(index)
    if not (man or {}).get("version"):  # no snapshot manifest (or an old one): name the version this export belongs to
        man = {**(man or {}), **index_release.version_info(X.flags)}
    sch = X.record_schema()
    by, bad = {}, []
    for r in recs:
        errs = X.validate(r, sch)
        if errs:
            bad.append(f"{r.get('id')}: {errs[0]}")
        by.setdefault(r["source"], []).append(r)
    if bad:
        raise ValueError(f"export-hf refused: {len(bad)} records fail {X.SCHEMA_FILE.name}, e.g. {bad[:3]}")
    side = {"works": T.WORKS_FILE, "concepts": T.CONCEPTS_FILE}
    for name, fn in side.items():  # the works and concepts tables: the snapshot's sidecar when there is one, else computed
        sp = Path(snapshot).with_name(fn) if snapshot else None
        if sp is not None and sp.is_file():
            rows = T.read_table(sp)
        elif snapshot:
            rows = []
        elif name == "works":
            rows = T.works_rows({r["id"]: r for rs in by.values() for r in rs})
        else:
            rows = T.concepts.public_rows()
        bad_t = [f"{r.get('id')}: {e[0]}" for r in rows if (e := X.validate(r, T.schema(name)))]
        if bad_t:
            raise ValueError(f"export-hf refused: {len(bad_t)} {name} rows fail their schema, e.g. {bad_t[:3]}")
        if rows:
            by[name] = rows
    (out / "data").mkdir(parents=True, exist_ok=True)
    configs, files = {}, {}
    for src in sorted(by):
        sch_src = T.schema(src) if src in TABLE_COLUMNS else sch
        feats = {k: _sorted_node(n) for k, n in schema_features(sch_src, by[src], TABLE_COLUMNS.get(src, TOP)).items()}
        p = out / "data" / f"{src}.jsonl"
        h = hashlib.sha256()
        with open(p, "w", encoding="utf-8") as f:
            for r in sorted(by[src], key=lambda r: r["id"]):
                line = json.dumps({k: cast(r.get(k), node) for k, node in feats.items()}, ensure_ascii=False,
                                  separators=(",", ":")) + "\n"
                f.write(line)
                h.update(line.encode())
        files[src] = h.hexdigest()
        configs[src] = (feats, len(by[src]), p.stat().st_size)
    (out / "README.md").write_text("---\n" + front_matter(configs, man) + "---\n\n" + card(configs, man), encoding="utf-8")
    (out / "croissant.json").write_text(json.dumps(croissant(configs, files, man), indent=1, ensure_ascii=False) + "\n",
                                        encoding="utf-8")
    n = sum(c[1] for c in configs.values())
    log(f"export-hf: {n} records in {len(configs)} configs, {time.time() - t0:.1f}s -> {out}")
    return {s: c[1] for s, c in configs.items()}
