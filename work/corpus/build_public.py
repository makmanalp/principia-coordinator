"""Build the public, bibliographic-only tables of the prior-art corpus.

Writes work/corpus/papers.tsv: one row per paper with ids, a link, citation string, year,
refereed flag, access kind, snowball hop, OpenAlex cited-by count, in-corpus in/out
degree and PageRank over work/corpus/graph.tsv; and work/corpus/index_public.jsonl:
the same plus the abstract (as published by OpenAlex/arXiv/Zenodo). Full text and the
theorem statements extracted from it stay in the local cache (INDEX.jsonl,
work/library/*/text.txt).

Cards (work/result-cards/cards.jsonl, paraphrased) go in as a `cards` array per paper and an n_cards column.

Usage: python3 -I work/corpus/build_public.py
"""
import ast
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PUBLIC = ("key", "citation", "year", "refereed", "access", "hop", "seed",
          "cited_by_count", "seeds_citing_or_cited")


def load_cards():
    """work/result-cards/cards.jsonl as {paper_key: [card, ...]} (paraphrased cards, public); {} when absent."""
    p = HERE.parent / "result-cards" / "cards.jsonl"
    out = {}
    if p.is_file():
        for l in open(p):
            if l.strip():
                c = json.loads(l)
                out.setdefault(c["paper_key"], []).append(c)
    return out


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


def link(k, ids):
    if ids.get("doi"):
        return "https://doi.org/" + ids["doi"]
    if ids.get("arxiv"):
        return "https://arxiv.org/abs/" + ids["arxiv"]
    if ids.get("zenodo"):
        return "https://zenodo.org/records/" + str(ids["zenodo"])
    return "https://openalex.org/" + k if k.startswith("W") else ""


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
    cards = load_cards()
    for k in sorted(set(cards) - keys):
        print(f"warning: cards for unknown paper key {k}")
    indeg = {k: 0 for k in nodes}
    outdeg = {k: 0 for k in nodes}
    for a, b in edges:
        outdeg[a] += 1
        indeg[b] += 1
    rows.sort(key=lambda r: -pr[r["key"]])
    with open(HERE / "papers.tsv", "w", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["rank", *PUBLIC, "doi", "arxiv", "zenodo", "url", "in_corpus_cited_by",
                    "in_corpus_cites", "pagerank", "n_cards"])
        pub = open(HERE / "index_public.jsonl", "w")
        for i, r in enumerate(rows, 1):
            ids = r.get("ids") or {}
            if isinstance(ids, str):
                try:
                    ids = ast.literal_eval(ids)
                except (ValueError, SyntaxError):
                    ids = {}
            k = r["key"]
            url = link(k, ids)
            w.writerow([i, *[str(r.get(c, "")).replace("\t", " ") for c in PUBLIC],
                        ids.get("doi", ""), ids.get("arxiv", ""), ids.get("zenodo", ""), url,
                        indeg[k], outdeg[k], f"{pr[k]:.6f}", len(cards.get(k, []))])
            rec = {"rank": i, **{c: r.get(c, "") for c in PUBLIC},
                   "ids": {a: b for a, b in ids.items() if a != "oa"}, "url": url,
                   "abstract": r.get("abstract", ""), "in_corpus_cited_by": indeg[k],
                   "in_corpus_cites": outdeg[k], "pagerank": round(pr[k], 6), "cards": cards.get(k, [])}
            pub.write(json.dumps(rec, ensure_ascii=False) + "\n")
        pub.close()
    print(f"papers.tsv: {len(rows)} papers, {len(edges)} in-corpus citation edges, {sum(map(len, cards.values()))} cards")


if __name__ == "__main__":
    main()
