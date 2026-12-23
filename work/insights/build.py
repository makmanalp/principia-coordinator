#!/usr/bin/env python3
"""Builds index.html from index.src.html + data.json (run analyze.py first). Stdlib only.

{{key}} in the template is replaced by a number computed here from data.json, so the prose cannot drift from the data;
an unknown key stops the build. The JSON is inlined for the charts and tables.
"""
import json, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
D = json.load(open(os.path.join(HERE, "data.json")))

R, M, T, KG, PR, C = D["runs"], D["by_model"], D["by_task"], D["kg"], D["pred"], D["curated"]
days = {d["day"][5:]: d for d in D["days"]}
tot = sum(m["usd"] for m in M.values())
unfin = sum(D["by_outcome"][o]["usd"] for o in ("released", "blocked", "handoff"))
late = [d for d in D["days"] if d["day"] >= "2026-12-12"]
lean, mx = T["Lean landing"], D["matrix"]
landed = D["by_outcome"]["landed"]["n"]


def top_of(task):
    """outside citations of the most cited graphed note of one task (0 if none)"""
    return max((t["teams"] for t in KG["top"] if t.get("task") == task), default=0)


def usd(x, nd=0):
    return f"${x:,.{nd}f}"


def pct(a, b):
    return f"{100 * a / b:.0f}%"


K = {
    "generated": D["generated"], "rows": R["rows"], "unique": R["unique"], "dups": R["rows"] - R["unique"], "total": usd(R["total"]),
    "naive": usd(R["naive_total"]), "first": R["first"], "last": R["last"],
    "fable_share": pct(M["Fable"]["usd"], tot), "opus_share": pct(M["Opus"]["usd"], tot), "sonnet_share": pct(M["Sonnet"]["usd"], tot),
    "fable_usd": usd(M["Fable"]["usd"]), "opus_usd": usd(M["Opus"]["usd"]), "sonnet_usd": usd(M["Sonnet"]["usd"]),
    "fable_med": usd(M["Fable"]["med"], 2), "opus_med": usd(M["Opus"]["med"], 2), "sonnet_med": usd(M["Sonnet"]["med"], 2),
    "classed": R["classed"], "classed_share": pct(R["classed_usd"], tot), "unclassed_share": pct(tot - R["classed_usd"], tot),
    "lean_n": lean["n"], "lean_usd": usd(lean["usd"]), "landed": landed, "per_landing": usd(lean["usd"] / landed, 2),
    "lean_rb": pct(lean["rb"], lean["n"]), "lean_rb_usd": usd(lean["rb_usd"]), "lean_opus_n": mx["Lean landing"]["Opus"]["n"],
    "res_n": T["Research (new maths)"]["n"], "res_fable_n": mx["Research (new maths)"]["Fable"]["n"],
    "res_usd": usd(T["Research (new maths)"]["usd"]), "res_med": usd(T["Research (new maths)"]["med"], 2),
    "lit_n": T["Literature"]["n"], "lit_sonnet_n": mx["Literature"]["Sonnet"]["n"], "lit_sonnet_med": usd(mx["Literature"]["Sonnet"]["med"], 2),
    "lit_fable_n": mx["Literature"]["Fable"]["n"], "lit_fable_med": usd(mx["Literature"]["Fable"]["med"], 2),
    "cr_n": T["Critic / replay"]["n"], "cr_usd": usd(T["Critic / replay"]["usd"]),
    "cr_opus_n": mx["Critic / replay"]["Opus"]["n"], "cr_fable_n": mx["Critic / replay"]["Fable"]["n"],
    "cr_opus_med": usd(mx["Critic / replay"]["Opus"]["med"], 2), "cr_fable_med": usd(mx["Critic / replay"]["Fable"]["med"], 2),
    "cr_opus_cites": KG["critic_by_model"]["Opus"]["teams"], "cr_fable_cites": KG["critic_by_model"]["Fable"]["teams"],
    "cr_opus_upc": usd(KG["critic_by_model"]["Opus"]["usd_per_cite"]), "cr_fable_upc": usd(KG["critic_by_model"]["Fable"]["usd_per_cite"]),
    "cr_opus_usd": usd(mx["Critic / replay"]["Opus"]["usd"]), "cr_fable_usd": usd(mx["Critic / replay"]["Fable"]["usd"]),
    "unfin": usd(unfin), "unfin_share": pct(unfin, tot), "unfin_n": sum(D["by_outcome"][o]["n"] for o in ("released", "blocked", "handoff")),
    "unfin_d1": pct(days["12-09"]["rb_usd"], days["12-09"]["usd"]), "unfin_d1_usd": usd(days["12-09"]["rb_usd"]),
    "unfin_late": pct(sum(d["rb_usd"] for d in late), sum(d["usd"] for d in late)),
    "blocked_n": D["by_outcome"]["blocked"]["n"], "blocked_med": usd(D["by_outcome"]["blocked"]["med"], 2),
    "released_n": D["by_outcome"]["released"]["n"], "released_usd": usd(D["by_outcome"]["released"]["usd"]),
    "ctx_lo": usd(D["ctx"][0]["med"], 2), "ctx_hi": usd(D["ctx"][-1]["med"], 2), "ctx_hi_n": D["ctx"][-1]["n"],
    "ctx_hi_usd": usd(D["ctx"][-1]["usd"]), "ctx_hi_share": pct(D["ctx"][-1]["usd"], tot),
    "ctx_150_share": pct(D["ctx"][-1]["usd"] + D["ctx"][-2]["usd"], tot), "ctx_150_n": pct(D["ctx"][-1]["n"] + D["ctx"][-2]["n"], R["unique"]),
    "pl_09": usd(days["12-09"]["per_landing"], 2), "pl_10": usd(days["12-10"]["per_landing"], 2), "pl_11": usd(days["12-11"]["per_landing"], 2),
    "pl_12": usd(days["12-12"]["per_landing"], 2), "landed_late": sum(d["landed"] for d in late),
    "tm_10": usd(days["12-10"]["think_med"], 2), "tm_14": usd(days["12-14"]["think_med"], 2),
    "tc_10": f'{days["12-10"]["think_ctx"]:.0f}k', "tc_14": f'{days["12-14"]["think_ctx"]:.0f}k',
    "n_10": days["12-10"]["n"], "n_13": days["12-13"]["n"],
    "tm_15": usd(days["12-15"]["think_med"], 2), "tc_15": f'{days["12-15"]["think_ctx"]:.0f}k', "n_15": days["12-15"]["n"],
    "usd_15": usd(days["12-15"]["usd"]),
    "p_logged": PR["logged"], "p_res": PR["resolved"], "p_hit": PR["counts"]["hit"], "p_part": PR["counts"]["partial"],
    "p_miss": PR["counts"]["miss"], "p_other": PR["counts"].get("other", 0), "p_conf": PR["with_conf"],
    "p_hit_share": pct(PR["counts"]["hit"], PR["resolved"] - PR["counts"].get("other", 0)),
    "p_miss_share": pct(PR["counts"]["miss"], PR["resolved"] - PR["counts"].get("other", 0)),
    "cal_lo_conf": PR["calib"][0]["mean_conf"], "cal_lo_score": PR["calib"][0]["score"],
    "cal_hi_conf": PR["calib"][2]["mean_conf"], "cal_hi_score": PR["calib"][2]["score"],
    "gap_n": len(C["gap_guesses"]), "gap_hit": sum(1 for g in C["gap_guesses"] if g[4] == "hit"),
    "gap_miss": sum(1 for g in C["gap_guesses"] if g[4] == "miss"),
    "rep_n": C["replays"]["total"], "rep_ok": C["replays"]["confirmed"], "rep_read": C["replays"]["added_reading"],
    "err_n": len(C["errata"]), "err_other": sum(1 for e in C["errata"] if e[3].startswith("other")),
    "err_rev": sum(1 for e in C["errata"] if e[3].startswith("own")), "err_self": sum(1 for e in C["errata"] if e[3].startswith("self")),
    "kg_snap": KG["snap"], "kg_nodes": f'{KG["nodes"]:,}', "kg_edges": f'{KG["edges"]:,}', "kg_kept": f'{KG["notes_kept"]:,}',
    "kg_total": f'{KG["notes_total"]:,}', "ours_total": KG["ours_total"], "ours_kept": KG["ours_kept"],
    "ours_cited": KG["notes_with_team_cite"], "ours_uncited_kept": KG["ours_kept"] - KG["notes_with_team_cite"],
    "teams_cites": KG["teams_cites"], "agents_cites": KG["agents_cites"], "self_cites": KG["self_cites"], "n_teams": KG["n_citing_teams"],
    "self_share": f'{KG["our_self_share"]}%', "proj_self_share": f'{KG["project_self_share"]}%', "out_to_others": KG["out_to_others"],
    "usd_per_cite": usd(tot / KG["teams_cites"]), "top_cites": KG["top"][0]["teams"],
    "top4_share": pct(sum(KG["citer_dist"][:4]), KG["teams_cites"]),
    "upc_cr": usd(KG["by_task"]["Critic / replay"]["usd_per_cite"]), "upc_res": usd(KG["by_task"]["Research (new maths)"]["usd_per_cite"]),
    "upc_syn": usd(KG["by_task"]["Synthesis / maps"]["usd_per_cite"]),
    "cr_cites": KG["by_task"]["Critic / replay"]["teams"], "res_cites": KG["by_task"]["Research (new maths)"]["teams"],
    "cr_wo_top": usd(T["Critic / replay"]["usd"] / max(1, KG["by_task"]["Critic / replay"]["teams"] - top_of("Critic / replay"))),
    "top_cr_cites": top_of("Critic / replay"), "top_syn_cites": top_of("Synthesis / maps"),
    "top_syn_teams": max((t["nteams"] for t in KG["top"] if t.get("task") == "Synthesis / maps" and t["teams"] == top_of("Synthesis / maps")), default=0),
    "syn_cites": KG["by_task"]["Synthesis / maps"]["teams"],
    "syn_wo_top": usd(T["Synthesis / maps"]["usd"] / max(1, KG["by_task"]["Synthesis / maps"]["teams"] - top_of("Synthesis / maps"))),
    "fable_notes": KG["ours_by_model_total"].get("Fable", 0), "opus_notes": KG["ours_by_model_total"].get("Opus", 0),
    "fable_upc": usd(KG["by_model"]["Fable"]["usd_per_cite"]), "opus_upc": usd(KG["by_model"]["Opus"]["usd_per_cite"]),
    "fable_cites": KG["by_model"]["Fable"]["teams"], "opus_cites": KG["by_model"]["Opus"]["teams"],
    "lean_files": KG["lean"]["files"], "lean_ref": KG["lean"]["teams"], "lean_files_ref": KG["lean"]["files_ref_by_teams"],
    "matched": KG["notes_matched"], "unmatched": KG["ours_kept"] - KG["notes_matched"],
    "posted_early": sum(v for k, v in KG["posted_by_day"].items() if k <= "2026-12-11"),
    "posted_late": sum(v for k, v in KG["posted_by_day"].items() if k >= "2026-12-12"),
    "cites_early": sum(d["teams"] for d in KG["by_day"] if d["day"] <= "2026-12-11"),
    "cites_late": sum(d["teams"] for d in KG["by_day"] if d["day"] >= "2026-12-12"),
    "hi_late": D["ctx_hi"]["late"], "hi_fable": D["ctx_hi"]["fable"], "blocked_taken": D["blocked_taken"],
    "ctx_ratio": f'{D["ctx"][-1]["med"] / D["ctx"][0]["med"]:.0f}',
    "span": f'{int(D["days"][0]["day"][8:])} to {int(D["days"][-1]["day"][8:])} December 2026',
    "ndays": ["eight", "nine", "ten", "eleven", "twelve", "thirteen", "fourteen"][len(D["days"]) - 8] if 8 <= len(D["days"]) <= 14 else str(len(D["days"])), "cr_run_share": pct(T["Critic / replay"]["n"], R["unique"]),
    "tok_out": R["tokens_out_M"], "tok_read": f'{R["tokens_read_M"]:,}', "tok_write": R["tokens_write_M"],
}
K["cpn_early"] = f'{K["cites_early"] / K["posted_early"]:.2f}'
K["cpn_late"] = f'{K["cites_late"] / K["posted_late"]:.2f}'
K["spend_early"] = usd(sum(d["usd"] for d in D["days"] if d["day"] <= "2026-12-11"))
K["spend_late"] = usd(sum(d["usd"] for d in late))
K["upc_early"] = usd(sum(d["usd"] for d in D["days"] if d["day"] <= "2026-12-11") / K["cites_early"])
K["upc_late"] = usd(sum(d["usd"] for d in late) / K["cites_late"])
K["nlate"] = str(len(late))


def cmp(a, b, a_name, b_name):
    """plain comparison of two costs per citation: 'about level' within 20%, else which one spent how much of the other"""
    if not a or not b:
        return "not comparable"
    r = a / b
    if 1 / 1.2 <= r <= 1.2:
        return "about level"
    lo, hi = (a_name, b_name) if r < 1 else (b_name, a_name)
    return f"{lo} cheaper, at {min(r, 1 / r):.0%} of {hi}'s cost per citation"


CR = KG["critic_by_model"]
K["cr_model_cmp"] = cmp(CR["Opus"]["usd_per_cite"], CR["Fable"]["usd_per_cite"], "Opus", "Fable")
K["cr_res_cmp"] = cmp(KG["by_task"]["Critic / replay"]["usd_per_cite"], KG["by_task"]["Research (new maths)"]["usd_per_cite"],
                      "critic and replay", "new research")
K["top_syn_teams_txt"] = f'{K["top_syn_teams"]} other team' + ("" if K["top_syn_teams"] == 1 else "s")

src = open(os.path.join(HERE, "index.src.html")).read()


def sub(m):
    k = m.group(1)
    if k not in K:
        raise SystemExit(f"unknown key {{{{{k}}}}}")
    return str(K[k])


out = re.sub(r"\{\{([a-z0-9_]+)\}\}", sub, src).replace("/*DATA*/null", json.dumps(D, separators=(",", ":")).replace("</", "<\\/"))
open(os.path.join(HERE, "index.html"), "w").write(out)
print("index.html", len(out), "bytes;", len(K), "keys")
if __name__ == "__main__" and os.environ.get("SHOWK"):
    for k, v in K.items():
        print(k, v)
