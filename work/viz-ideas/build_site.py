#!/usr/bin/env python3 -I
"""Pandoro68 (#151): assemble index.html from index.src.html + data.json (run build_data.py first)."""
import os
here = os.path.dirname(os.path.abspath(__file__))
s = open(os.path.join(here, "index.src.html"), encoding="utf-8").read()
d = open(os.path.join(here, "data.json"), encoding="utf-8").read()
assert s.count("/*DATA*/") == 1
d = d.replace("</", "<\\/")  # keep the JSON from closing the script tag
open(os.path.join(here, "index.html"), "w", encoding="utf-8").write(s.replace("/*DATA*/", d))
print("index.html", len(s) + len(d), "bytes")
