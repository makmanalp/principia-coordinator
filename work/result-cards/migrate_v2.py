#!/usr/bin/env python3
"""One-shot v1->v2 migration of cards.jsonl (kept for the record). Usage: migrate_v2.py < v1 > v2"""
import json, sys, re
Q = {2:"distributional",3:"distributional",4:"structural",5:"distributional",6:"distributional",19:"lower_bound_count",20:"lower_bound_count",
 23:"distributional",24:"rate",25:"structural",27:"structural",28:"distributional",29:"distributional",30:"distributional",31:"distributional",
 32:"distributional",37:"distributional",39:"rate",40:"structural",46:"rate",49:"rate"}
# (index, constant name) -> role ; numeric override
R = {(10,"2t"):"bound",(16,"m_max"):"threshold",(17,"xmin_bound"):"bound",(18,"exponent"):"exponent",(19,"lambda"):"other",(21,"exponent"):"exponent",
 (22,"c_min"):"exponent",(24,"coef"):"other",(25,"order"):"count",(26,"n_max"):"threshold",(28,"drift"):"rate",(30,"exp"):"rate",(31,"exp"):"rate",
 (33,"tolerance"):"bound",(33,"modulus"):"other",(34,"c"):"other",(37,"p"):"density",(38,"beta"):"other",(41,"c"):"threshold",(41,"L"):"other",
 (42,"L"):"other",(43,"rate"):"rate",(44,"rate"):"rate",(46,"A"):"other",(48,"rate"):"rate",(2,"n'"):"threshold"}
NUMV = {(22,"c_min"):0.79248}
MAPNOTE = {"C":"C: 3x+1 on odd, x/2 on even (as normalised; check paper's own T/C use)","T":"T: (3x+1)/2 on odd, x/2 on even","syracuse":"odd-to-odd Syracuse map",
 "generalized":"generalized map family (paper's own parametrisation)"}
FAIR = {"W2064345721","W2033304944","W2090515430","W1987331682"}
FULLTEXT = {"W2064345721","W2090515430","W1987331682","W2580812699","W2897310037"}
PURE_PROB = {32}
for i, l in enumerate(sys.stdin):
    c = json.loads(l)
    if c["quantifier"] == "other": c["quantifier"] = Q[i]
    for k in c["constants"]:
        key = (i, k["name"]); k["role"] = R.get(key, "other")
        if key in NUMV: k["expr"] = str(k["value"]); k["value"] = NUMV[key]
    for x in c["project_links"]: x["basis"] = "note_cites"
    if i in PURE_PROB: c["world_blind"] = "not_applicable"
    c["map_note"] = MAPNOTE.get(c["map"], "paper convention, see claim")
    c["statement_source"] = "fulltext" if c["paper_key"] in FULLTEXT else "statements"
    c["ocr_quality"] = "fair" if c["paper_key"] in FAIR else "good"
    print(json.dumps(c, ensure_ascii=False))
