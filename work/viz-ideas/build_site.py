#!/usr/bin/env python3 -I
"""Pandoro68 (#151): assemble index.html from index.src.html + data.json (run build_data.py first)."""
import os
here = os.path.dirname(os.path.abspath(__file__))
s = open(os.path.join(here, "index.src.html"), encoding="utf-8").read()
import json
data = json.load(open(os.path.join(here, "data.json"), encoding="utf-8"))
data.pop("graph", None)  # the knowledge graph moved to its own page (build_data.py still writes it)
d = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
assert s.count("/*DATA*/") == 1
d = d.replace("</", "<\\/")  # keep the JSON from closing the script tag
open(os.path.join(here, "index.html"), "w", encoding="utf-8").write(s.replace("/*DATA*/", d))
print("index.html", len(s) + len(d), "bytes")
