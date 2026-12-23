#!/usr/bin/env python3 -I
"""Pandoro71 (#147), Pandoro94: index.html from index.src.html (the page fetches data.json beside it; run build_data.py
first). Also inlines ROS, node id -> Rosetta row slug on the ideas page (#rosetta-<slug>, slugs from
work/viz-ideas/build_data.py): outside-idea nodes by their term, other nodes whose label is a Rosetta key or term head."""
import json, os, re, sys
here = os.path.dirname(os.path.abspath(__file__))


def viz_dir():
    """work/viz-ideas is untracked local data: this checkout's copy, else the main checkout's (principia/paths.py)."""
    sys.path.append(os.path.join(here, "..", ".."))
    try:
        from principia import paths
    except ImportError:
        return os.path.join(here, "..", "viz-ideas")
    return str(paths.data_path("viz_ideas", quiet=True))


def load_ideas():
    """build_data.py of viz-ideas (rosetta(), plain_term(), search_phrase()), or None when it is absent."""
    d = viz_dir()
    if not os.path.isfile(os.path.join(d, "build_data.py")):
        print("work/viz-ideas/build_data.py not found (%s): building without Rosetta links" % d, file=sys.stderr)
        return None
    sys.path.insert(0, d)
    import build_data
    return build_data


ideas = load_ideas()


def ros_links(nodes, rows):
    norm = lambda s: re.sub(r"\s+", " ", ideas.plain_term(s).lower())
    by_term = {norm(r["term"]): r["slug"] for r in rows}
    heads = {}
    for r in rows:  # label heads: the key label and the term up to its first parenthesis / comma / slash
        for h in (r.get("key"), ideas.search_phrase(r)):
            if h and len(h) >= 4:
                heads.setdefault(norm(h), r["slug"])
    out = {}
    for n in nodes:
        if n.get("k") == "r" and n.get("term"):
            t = norm(n["term"])
            sl = by_term.get(t) or next((v for k, v in by_term.items() if min(len(k), len(t)) >= 24 and k[:24] == t[:24]), None)
        else:
            sl = heads.get(norm(re.sub(r"\.lean$", "", n.get("t", ""))))
        if sl:
            out[n["id"]] = sl
    return out


s = open(os.path.join(here, "index.src.html"), encoding="utf-8").read()
d = json.load(open(os.path.join(here, "data.json"), encoding="utf-8"))
assert {"nodes", "edges", "clusters", "fields", "snap"} <= set(d), "data.json incomplete"
ros = ros_links(d["nodes"], ideas.rosetta()) if ideas else {}
views = json.load(open(os.path.join(here, "views.json"), encoding="utf-8"))
names = {c["name"] for c in d["clusters"]}
for key, view in views.items():
    assert re.fullmatch(r"[a-z][a-z0-9-]*", key), "preset key must be lowercase letters, digits and hyphens: " + key
    for name in view["state"].get("directions", []):
        if name not in names:
            print("views.json:", key, "names a direction not in data.json:", name, file=sys.stderr)
assert s.count("/*VIEWS*/{}") == 1
s = s.replace("/*VIEWS*/{}", json.dumps(views, ensure_ascii=False, separators=(",", ":")))
assert s.count("/*ROS*/{}") == 1
s = s.replace("/*ROS*/{}", json.dumps(ros, ensure_ascii=False, separators=(",", ":")))
open(os.path.join(here, "index.html"), "w", encoding="utf-8").write(s)
print("index.html", len(s), "bytes; data.json", len(d["nodes"]), "nodes", len(d["edges"]), "edges; Rosetta links", len(ros),
      "(%d outside ideas)" % sum(1 for k in ros if k.startswith("R:")), "; views", len(views))
