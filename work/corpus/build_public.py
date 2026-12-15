"""Build the public, bibliographic-only tables of the prior-art corpus.

Writes work/corpus/papers.tsv: one row per paper with ids, citation string, year,
refereed flag, access kind, snowball hop, OpenAlex cited-by count, in-corpus in/out
degree and PageRank over work/corpus/graph.tsv. No abstracts, statements, constants
or full text (those stay in the local cache: INDEX.jsonl, work/library/*/text.txt).

Usage: python3 -I work/corpus/build_public.py
"""
import ast
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PUBLIC = ("key", "citation", "year", "refereed", "access", "hop", "seed",
          "cited_by_count", "seeds_citing_or_cited")


def pagerank(nodes, edges, d=0.85, iters=100):
    out = {n: [] for n in nodes}
    for a, b in edges:
        out[a].append(b)
    n = len(nodes)
    pr = {k: 1 / n for k in nodes}
    for _ in range(iters):
        sink = sum(pr[k] for k in nodes if not out[k]) / n
        new = {k: (1 - d) / n + d * sink for k in nodes}
        for a in nodes:
            if out[a]:
                share = d * pr[a] / len(out[a])
                for b in out[a]:
                    new[b] += share
        pr = new
    return pr


def main():
    rows = [json.loads(l) for l in open(HERE / "INDEX.jsonl")]
    keys = {r["key"] for r in rows}
    edges = []
    with open(HERE / "graph.tsv") as f:
        for e in csv.DictReader(f, delimiter="\t"):
            if e.get("relation", "cites") == "cites" and e["from"] in keys and e["to"] in keys:
                edges.append((e["from"], e["to"]))
    nodes = sorted(keys)
    pr = pagerank(nodes, edges)
    indeg = {k: 0 for k in nodes}
    outdeg = {k: 0 for k in nodes}
    for a, b in edges:
        outdeg[a] += 1
        indeg[b] += 1
    rows.sort(key=lambda r: -pr[r["key"]])
    with open(HERE / "papers.tsv", "w", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["rank", *PUBLIC, "doi", "arxiv", "zenodo", "in_corpus_cited_by",
                    "in_corpus_cites", "pagerank"])
        for i, r in enumerate(rows, 1):
            ids = r.get("ids") or {}
            if isinstance(ids, str):
                try:
                    ids = ast.literal_eval(ids)
                except (ValueError, SyntaxError):
                    ids = {}
            k = r["key"]
            w.writerow([i, *[str(r.get(c, "")).replace("\t", " ") for c in PUBLIC],
                        ids.get("doi", ""), ids.get("arxiv", ""), ids.get("zenodo", ""),
                        indeg[k], outdeg[k], f"{pr[k]:.6f}"])
    print(f"papers.tsv: {len(rows)} papers, {len(edges)} in-corpus citation edges")


if __name__ == "__main__":
    main()
