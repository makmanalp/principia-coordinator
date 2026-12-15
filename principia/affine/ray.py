"""The run pipeline for one ray config: pool -> price re-check -> labels -> forest -> replay -> tiling -> R_d -> manifest.

Output folder: pool.tsv (helpers kept, with receipts), classes.txt (copy of the class list, if any), labels.txt, leaves.txt ('residue depth', DFS order), wit.txt,
used.tsv (helpers on the chains, with receipts), rd.tsv, hull.txt + off.txt (sieved mode), open.txt (only if something stays open), manifest.json.
"""
from __future__ import annotations

import os
import time

from . import checks, forest, labels, pools, sieve


def say(*a):
    print(*a, flush=True)


def build_pool(cfg, log=say):
    price = pools.get_price(cfg.price)
    pc = cfg.pool
    cat = pools.load_catalogue(cfg.path(pc.get("catalogue") or None))
    src = pc.get("source", "gen")
    if src == "gen":
        rows = pools.generate(cfg.A, cfg.S, price, cat, centres=tuple(pc.get("centres", (0, 1, -1, -5, -17))),
                              near=tuple(pc.get("near", (0, 1))))
    else:
        rows = pools.read_pool(cfg.path(src))
    keep, why = pools.filter_pool(cfg.A, cfg.S, rows, price, cat, pc.get("maxbits"))
    log("pool: %d rows, kept %d, dropped %s (price %s)" % (len(rows), len(keep), why or "none", price.describe()))
    return keep


def run(cfg, outdir, jobs=None, P=None, engine=None, do_replay=True, log=say):
    os.makedirs(outdir, exist_ok=True)
    t0 = time.time()
    fc = cfg.forest
    jobs = jobs if jobs is not None else int(fc.get("jobs", 1))
    P = P if P is not None else int(fc.get("P", 0))
    engine = engine or fc.get("engine", "auto")
    keep = build_pool(cfg, log)
    pools.write_pool(os.path.join(outdir, "pool.tsv"), keep, "helpers for B(t) = %d + %d t" % (cfg.A, cfg.S))
    lab = labels.build(cfg.A, cfg.S, [(X, Y) for X, Y, _c, _r in keep])
    if lab is None:
        raise SystemExit("arms already joined at depth 0")
    lp = os.path.join(outdir, "labels.txt")
    lab.write(lp)
    log("labels %d, components %d, R1 %d" % (len(lab), lab.ncomp, lab.R1))
    classes = checks.read_classes(cfg.path(cfg.classes)) if cfg.classes else None
    if classes is not None:                       # keep the package self-contained (check-export reads it)
        with open(os.path.join(outdir, "classes.txt"), "w", newline="\n") as f:
            f.writelines("%d %d\n" % rb for rb in classes)
    hull, hmeta = cfg.load_hull()
    if hull is not None:
        sieve.write_pairs(os.path.join(outdir, "hull.txt"), hull, hmeta["statement"])
        classes = hull
        log("hull: %d cylinders, mass %s (%s)" % (len(hull), hmeta["mass"], hmeta["statement"]))
    res = forest.run_forest(lp, cfg.limit, classes, P=P, jobs=jobs, engine=engine, witness=True, log=log)
    if hull is not None:
        lv, wt = sieve.clip(res.leaves, res.wit, hull)
        order = sorted(range(len(lv)), key=lambda i: forest.dfs_key(lv[i]))
        res.leaves, res.wit = [lv[i] for i in order], [wt[i] for i in order]
        off = sieve.off_leaves(hull)
        sieve.write_pairs(os.path.join(outdir, "off.txt"), off, "off leaves: disjoint from the hull, never descended")
        log("sieved: %d off leaves" % len(off))
    with open(os.path.join(outdir, "leaves.txt"), "w", newline="\n") as f:
        f.write(res.leaf_text())
    with open(os.path.join(outdir, "wit.txt"), "w", newline="\n") as f:
        f.write(res.wit_text())
    op = os.path.join(outdir, "open.txt")
    if res.opened:
        with open(op, "w", newline="\n") as f:
            f.writelines("%d %d\n" % x for x in res.opened)
    elif os.path.exists(op):
        os.remove(op)
    log("forest: %d leaves, %d open at limit %d, max depth %s (%.0fs)" % (
        len(res.leaves), len(res.opened), cfg.limit, max((d for r, d in res.leaves), default="-"), time.time() - t0))
    summary = {"leaves": len(res.leaves), "open": len(res.opened),
               "leaves_sha256": checks.sha256_file(os.path.join(outdir, "leaves.txt"))}
    write_rd(outdir, res.leaves, classes)
    if not res.opened:
        summary["tiling"] = tile(res.leaves, classes, outdir if hull is not None else None)
    if do_replay and not res.opened:
        summary.update(replay_dir(cfg, outdir, keep, log))
    params = cfg.params()
    if hull is not None:
        hmeta["sha256"] = checks.sha256_file(os.path.join(outdir, "hull.txt"))
        params["hull"] = hmeta
    params["result"] = summary
    checks.write_manifest(outdir, params)
    log("leaves sha256 %s" % summary["leaves_sha256"])
    return summary


def write_rd(outdir, leaves, classes=None):
    if not leaves:
        return
    with open(os.path.join(outdir, "rd.tsv"), "w", newline="\n") as f:
        f.write("# depth\tR_d (non-leaf nodes visited)\tleaves at depth\n")
        f.writelines("%d\t%d\t%d\n" % r for r in checks.rd_curve(leaves, classes))


def tile(leaves, classes, sieved_dir=None):
    """tiling of the classes (or all t); for a sieved folder: chain + off leaves tile Z_2 and off leaves miss the hull
    (both re-read from the folder, by residue)."""
    if sieved_dir is None:
        return checks.tiling(leaves, classes)
    hull = checks.read_leaves(os.path.join(sieved_dir, "hull.txt"))
    off = checks.read_leaves(os.path.join(sieved_dir, "off.txt"))
    return sieve.check_sieved(leaves, off, hull)


def replay_dir(cfg, outdir, keep=None, log=say):
    """replay wit.txt of an output folder against the config's pool (regenerated, or pool.tsv of the folder)."""
    if keep is None:
        price = pools.get_price(cfg.price)
        cat = pools.load_catalogue(cfg.path(cfg.pool.get("catalogue") or None))
        keep, _ = pools.filter_pool(cfg.A, cfg.S, pools.read_pool(os.path.join(outdir, "pool.tsv")), price, cat,
                                    cfg.pool.get("maxbits"))
    helpers = {}
    for X, Y, cls, rec in keep:
        helpers.setdefault((X, Y), (cls, rec))
    leaves, wits = checks.read_wit(os.path.join(outdir, "wit.txt"))
    lv = checks.read_leaves(os.path.join(outdir, "leaves.txt"))
    if lv != leaves:
        raise checks.ReplayError("leaves.txt and wit.txt disagree")
    used, st = checks.replay(cfg.A, cfg.S, helpers, leaves, wits)
    classes = checks.read_classes(cfg.path(cfg.classes)) if cfg.classes else None
    st["tiling"] = tile(leaves, classes, outdir if cfg.hull else None)
    pools.write_pool(os.path.join(outdir, "used.tsv"), [(X, Y, c, r) for (X, Y), (c, r) in sorted(used.items())],
                     "used helpers for B(t) = %d + %d t, price re-checked" % (cfg.A, cfg.S))
    log("REPLAY OK: %s" % st)
    return {"replay": st}
