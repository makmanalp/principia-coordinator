#!/usr/bin/env python3 -I
"""Pandoro71 (#147): index.html from index.src.html (the page fetches data.json beside it; run build_data.py first)."""
import json, os
here = os.path.dirname(os.path.abspath(__file__))
s = open(os.path.join(here, "index.src.html"), encoding="utf-8").read()
d = json.load(open(os.path.join(here, "data.json"), encoding="utf-8"))
assert {"nodes", "edges", "clusters", "fields", "snap"} <= set(d), "data.json incomplete"
open(os.path.join(here, "index.html"), "w", encoding="utf-8").write(s)
print("index.html", len(s), "bytes; data.json", len(d["nodes"]), "nodes", len(d["edges"]), "edges")
