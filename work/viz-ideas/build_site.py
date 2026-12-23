#!/usr/bin/env python3 -I
"""Pandoro68 (#151), Pandoro86: assemble index.html from index.src.html + data.json.

The local, network-free parts (rosetta from docs/ROSETTA.md, the cheap-tests matrix, the barriers table)
are re-read from their sources on every build and written back into data.json; the graph and the forest
come from data.json as build_data.py last wrote them. Also refreshed: kg (Rosetta rows with a knowledge-graph
match, read from work/kg/data.json) and survey (survey.json, the "Project vs the literature" section).  Run from anywhere:  python3 -I work/viz-ideas/build_site.py
"""
import json, os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import build_data  # noqa: E402

dpath = os.path.join(here, "data.json")
data = json.load(open(dpath, encoding="utf-8"))
data["rosetta"] = build_data.rosetta()
data["kg"] = build_data.kg_links(data["rosetta"])  # Rosetta slug -> knowledge-graph link (work/kg/data.json)
data["survey"] = build_data.survey(data["rosetta"])
data["matrix"] = build_data.matrix()
data["barriers"] = build_data.barriers()
data["tiles"] = build_data.tiles()
data["e8"] = build_data.e8()  # the E8 thread section (e8.json)
data["hard"] = build_data.hard_case()  # 1c, one hard case (work/p297-one-hard-case/groups.json)
data["atlas"] = build_data.proof_atlas()  # 1d, proof atlas of the cycle half (work/proof-atlas/atlas.json)
data["cx"] = build_data.cx_catalogue()  # 1d, counterexample properties (work/cx-catalogue/properties.jsonl)
json.dump(data, open(dpath, "w", encoding="utf-8"), separators=(",", ":"))

s = open(os.path.join(here, "index.src.html"), encoding="utf-8").read()
data.pop("graph", None)  # the knowledge graph moved to its own page (build_data.py still writes it)
d = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
assert s.count("/*DATA*/") == 1
d = d.replace("</", "<\\/")  # keep the JSON from closing the script tag
open(os.path.join(here, "index.html"), "w", encoding="utf-8").write(s.replace("/*DATA*/", d))
print("index.html", len(s) + len(d), "bytes | rosetta", len(data["rosetta"]), "| matrix", len(data["matrix"]["cells"]),
      "| barriers", len(data["barriers"]["cells"]), "+", len(data["barriers"]["special"]), "special | tiles", len(data["tiles"]["tiles"]),
      "| kg links", len(data["kg"]), "| survey rows", len(data["survey"]["rows"]))
