"""principia affine: 2-adic affine forests from a ray config.

  principia affine run CONFIG --out DIR [--jobs N] [--P BITS] [--engine auto|c|py] [--no-replay]
        pool -> price re-check -> labels -> forest -> replay -> tiling -> R_d -> manifest (see principia/affine/README.md)
  principia affine replay CONFIG DIR      independent plain-integer replay of DIR/wit.txt (writes DIR/used.tsv)
  principia affine rd DIR [--classes F]   R_d table from DIR/leaves.txt (or a leaf file)
  principia affine manifest DIR [--config CONFIG]   write DIR/manifest.json (sha256 of every file)
  principia affine check-export DIR [--catalogue F] [--classes F] [--A A --S S] [--hull F] [--allow-plugin]
        strict data-only verifier of a forest package: integer-only parsing, sha256 vs manifest, price + receipts,
        labels, replay, tiling (exit 1 with the failing stage)
  principia affine estimate CONFIG [--n N] [--seed S] [--limit D]
        leaf-count estimate from random root-to-leaf walks (E[2^depth], 95% CI) to size a run before launching
  principia affine contacts [--depth D]   anton's first-contact template counts per depth
  principia affine pool CONFIG --out FILE generate (or re-check) the helper pool only
  principia affine pairs --S0 A --S1 B --clock K [--c 1 --e 0] [--max-clock N] [--budget NODES] [--residue r/m] [--out F.tsv]
        complete pruned census of callers D(w) whose arms D and 9D-1 meet the heads of the source line (straight and
        crossed), TSV + JSON summary with honest partial coverage; `pairs --replay F.tsv [--perturb]` re-checks it exactly
  principia affine compile                compile the C core (cc -O2) and print its path
Long runs: start them with `./p jobs run <name> --owner <you> -- ./p affine run ...`.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
from fractions import Fraction

from . import checks, config, contacts, estimate, export, forest, labels, pools, ray


def main(argv=None):
    ap = argparse.ArgumentParser(prog="principia affine", description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd")
    p = sub.add_parser("run", help="full pipeline for a ray config")
    p.add_argument("config")
    p.add_argument("--out", required=True)
    p.add_argument("--jobs", type=int)
    p.add_argument("--P", type=int, help="cylinder bits (t mod 2^P per job)")
    p.add_argument("--engine", choices=["auto", "c", "py"])
    p.add_argument("--no-replay", action="store_true")
    p = sub.add_parser("replay", help="replay DIR/wit.txt")
    p.add_argument("config")
    p.add_argument("dir")
    p = sub.add_parser("rd", help="R_d table")
    p.add_argument("dir")
    p.add_argument("--classes")
    p = sub.add_parser("manifest", help="sha256 manifest of an output folder")
    p.add_argument("dir")
    p.add_argument("--config")
    p = sub.add_parser("check-export", help="strict verifier of a forest package (ours or foreign)")
    p.add_argument("dir")
    p.add_argument("--catalogue", help="catalogue TSV or ledger folder (default: the shipped snapshot)")
    p.add_argument("--classes", help="class file, if the package has classes but no classes.txt")
    p.add_argument("--A", help="expected buyer constant (must match the manifest)")
    p.add_argument("--S", help="expected buyer slope, e.g. 2^29*3^16")
    p.add_argument("--allow-plugin", action="store_true", help="allow a module:attr price plug-in (imports code)")
    p.add_argument("--hull", help="the hull you trust (sieved packages: hull.txt must equal it)")
    p = sub.add_parser("estimate", help="leaf-count estimate from random walks")
    p.add_argument("config")
    p.add_argument("--n", type=int, default=1000, help="number of walks (default 1000)")
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--limit", type=int, help="override the config's depth limit")
    p = sub.add_parser("contacts", help="first-contact template counts")
    p.add_argument("--depth", type=int, default=10)
    p = sub.add_parser("pool", help="pool only")
    p.add_argument("config")
    p.add_argument("--out", required=True)
    sub.add_parser("compile", help="compile the C core")
    p = sub.add_parser("pairs", help="pair-law caller census (D and 9D-1 meet the source heads), or --replay a TSV")
    p.add_argument("--S0", help="source line S(k) = S0 + S1 k (ints or '2^31*3^22')")
    p.add_argument("--S1")
    p.add_argument("--clock", type=int, help="source clock K (2^K must divide S1)")
    p.add_argument("--sub", default="0,1", help="restrict to k = R + M w, as 'R,M' (default 0,1)")
    p.add_argument("--c", type=float, default=1.0, help="price bound D < c 2^e S (slopes, log2), default c=1")
    p.add_argument("--e", type=int, default=0)
    p.add_argument("--max-clock", type=int, default=64, help="clock bound K for callers (<= 190)")
    p.add_argument("--budget", type=int, default=0, help="node budget over both orientations (0 = none)")
    p.add_argument("--residue", help="donor residue filter 'r/m', m = 2^a 3^b: keep callers with D = r mod m (clock >= a, D slope divisible by 3^b)")
    p.add_argument("--kinds", default="SX", help="S straight, X crossed")
    p.add_argument("--omax-drop", type=int, default=0, help="lower the odd-step bound (e.g. 2 when D = 1 mod 9 is known)")
    p.add_argument("--engine", choices=["auto", "c", "py"], default="auto")
    p.add_argument("--out", help="TSV output (default: stdout)")
    p.add_argument("--summary", help="write the JSON summary here (default: last line on stderr)")
    p.add_argument("--replay", metavar="TSV", help="replay mode: exact identity + random big samples for every caller in TSV")
    p.add_argument("--perturb", action="store_true", help="with --replay: +2^20, +2^K, slope x3 must break every contact")
    p = sub.add_parser("ternary", help="ternary (3-adic class) forest on a line b = A + S n from a hop pool")
    p.add_argument("pool", help="pool JSON, or leaves119.json (anton's leaves, extract.py format) with --from-leaves")
    p.add_argument("--from-leaves", action="store_true", help="POOL is a leaves file: build the pool from its hops")
    p.add_argument("--A", default="3512105790603346", help="line constant (default anton's b0)")
    p.add_argument("--S", default="2^32*3^13")
    p.add_argument("--shift", default="0", help="add this to A, e.g. 2^32*3^10 for a neighbour line")
    p.add_argument("--emax", type=int, default=9, help="deepest 3-adic class exponent")
    p.add_argument("--out", help="write leaves.json here")
    p.add_argument("--save-pool", help="write the pool JSON here")
    p = sub.add_parser("ternary-scan", help="time-capped generator scan of one label over catalogue classes, clocks and odd counts")
    p.add_argument("--j", type=int, required=True)
    p.add_argument("--c", required=True)
    p.add_argument("--upper", action="store_true")
    p.add_argument("--k", default="60,92", help="clock window lo,hi")
    p.add_argument("--paired", action="store_true", help="scan the refined classes of the paired (P) books instead of the Shield catalogue")
    p.add_argument("--a-min", type=int, default=0, help="with --paired: only classes whose modulus has 2-adic exponent >= this")
    p.add_argument("--a-max", type=int, default=999, help="with --paired: ... and <= this (the hits live at small a: a <= ~44)")
    p.add_argument("--classes", type=int, default=0, help="first N catalogue classes (0 = all)")
    p.add_argument("--class-from", type=int, default=0, help="start at this catalogue class index (with --classes: a slice)")
    p.add_argument("--budget", type=float, default=60, help="seconds")
    p.add_argument("--maxnodes", type=int, default=200000)
    p.add_argument("--emax", type=int, default=9)
    p.add_argument("--engine", default="auto", choices=("auto", "c", "python"), help="C core (compiled on demand) or Python reference")
    p.add_argument("--procs", type=int, default=2, help="worker processes over (class, k) tasks")
    p.add_argument("--A", default="3512105790603346")
    p.add_argument("--S", default="2^32*3^13")
    p.add_argument("--shift", default="0")
    p.add_argument("--out", help="pool JSON (appended hops are merged with an existing file)")
    p = sub.add_parser("ternary-gen", help="bounded hop generator: all helpers of one label/class/clock/odd-count cell")
    p.add_argument("--j", type=int, required=True)
    p.add_argument("--c", required=True, help="label offset, e.g. -16 or 10/2187")
    p.add_argument("--class", dest="cls", required=True, help="catalogue class 'x,y,start'")
    p.add_argument("-k", type=int, required=True)
    p.add_argument("-o", type=int, required=True)
    p.add_argument("--upper", action="store_true", help="label is the upper end T^k(9x-1)")
    p.add_argument("--maxnodes", type=int, default=2000000)
    p.add_argument("--emax", type=int, default=9)
    p.add_argument("--A", default="3512105790603346")
    p.add_argument("--S", default="2^32*3^13")
    a = ap.parse_args(argv)
    if a.cmd == "run":
        raw = config.load_raw(a.config)
        if config.is_map_config(raw):
            from . import mapforest, maps
            try:
                s = mapforest.run(raw, a.out)
            except maps.MapError as e:
                print("MAP CONFIG REJECTED %s" % e)
                return 1
            return 0 if not (s["open"] or s["runaway"]) else 3
        cfg = config.load(a.config)
        s = ray.run(cfg, a.out, jobs=a.jobs, P=a.P, engine=a.engine, do_replay=not a.no_replay)
        return 0 if not s["open"] else 3
    if a.cmd == "replay":
        raw = config.load_raw(a.config)
        if config.is_map_config(raw):
            from . import mapforest, maps
            name, mp, g = mapforest.load_config(raw)
            try:
                mapforest.verify_files(a.dir, mp, g, print)
            except mapforest.VerifyError as e:
                print("REPLAY FAILED %s" % e)
                return 1
            return 0
        ray.replay_dir(config.load(a.config), a.dir)
        return 0
    if a.cmd == "rd":
        f = os.path.join(a.dir, "leaves.txt") if os.path.isdir(a.dir) else a.dir
        lv = checks.read_leaves(f)
        cl = checks.read_classes(a.classes) if a.classes else None
        print("# leaves %d, sha256 %s" % (len(lv), checks.sha256_file(f)))
        print("# depth\tR_d\tleaves")
        for r in checks.rd_curve(lv, cl):
            print("%d\t%d\t%d" % r)
        return 0
    if a.cmd == "manifest":
        params = config.load(a.config).params() if a.config else None
        m = checks.write_manifest(a.dir, params)
        print(json.dumps(m["files"], indent=1))
        return 0
    if a.cmd == "check-export":
        try:
            st = export.check_export(a.dir, a.catalogue, a.classes, a.allow_plugin,
                                     config.parse_int(a.A) if a.A else None, config.parse_int(a.S) if a.S else None,
                                     log=print, hull_file=a.hull)
        except export.ExportError as e:
            print("EXPORT REJECTED %s" % e)
            return 1
        print("EXPORT OK: %s" % st)
        return 0
    if a.cmd == "estimate":
        cfg = config.load(a.config)
        keep = ray.build_pool(cfg)
        lab = labels.build(cfg.A, cfg.S, [(X, Y) for X, Y, _c, _r in keep])
        if lab is None:
            print("arms already joined at depth 0: one leaf")
            return 0
        dom = cfg.load_hull()[0] or (checks.read_classes(cfg.path(cfg.classes)) if cfg.classes else None)
        e = estimate.estimate(lab.L, a.limit or cfg.limit, a.n, a.seed, dom)
        print(estimate.report(e))
        return 0
    if a.cmd == "pairs":
        return _pairs(a)
    if a.cmd == "contacts":
        for d, n in enumerate(contacts.template_counts(a.depth), 1):
            print("%d\t%d" % (d, n))
        return 0
    if a.cmd == "pool":
        cfg = config.load(a.config)
        keep = ray.build_pool(cfg)
        pools.write_pool(a.out, keep, "helpers for B(t) = %d + %d t" % (cfg.A, cfg.S))
        return 0
    if a.cmd == "ternary":
        from . import ternary as TN
        line = TN.Line(config.parse_int(a.A) + config.parse_int(a.shift), config.parse_int(a.S))
        if a.from_leaves:
            base = TN.Line(config.parse_int(a.A), config.parse_int(a.S))
            pool = TN.pool_from_leaves(base, json.load(open(a.pool)))     # offsets read on the line of the data
            for h in pool:
                TN.derive(line, h)                                        # domains re-derived on the target line
        else:
            pool = TN.load_pool(a.pool)
            for h in pool:
                TN.derive(line, h)
        if a.save_pool:
            TN.save_pool(pool, a.save_pool)
        leaves, opened = TN.forest(line, pool, a.emax)
        kr, dis = TN.tiling([(L.r, L.e) for L in leaves] + opened)
        bad = [(L.r, L.e, TN.replay_leaf(line, L)) for L in leaves]
        bad = [x for x in bad if x[2]]
        m = sum(Fraction(1, 3 ** e) for r, e in opened)
        print("pool %d hops; leaves %d, open classes %d (open measure %s); Kraft %s, disjoint %s; replay failures %d"
              % (len(pool), len(leaves), len(opened), m, kr, dis, len(bad)))
        if a.out:
            json.dump([{"r": L.r, "e": L.e, "chain": [{"src": h.src, "k": h.k, "fwd": fw, "lo": TN.lab_str(h.lo),
                                                        "up": TN.lab_str(h.up)} for h, fw in L.chain]}
                       for L in leaves], open(a.out, "w", newline="\n"))
        return 0 if not opened and not bad and dis and kr == 1 else 3
    if a.cmd == "ternary-scan":
        from . import ternary as TN, ternary_gen as TG
        line = TN.Line(config.parse_int(a.A) + config.parse_int(a.shift), config.parse_int(a.S))
        cl = TG.paired_classes(a.a_min, a.a_max, line.A << 30) if a.paired else TG.classes_of()
        cl = cl[a.class_from:][:a.classes] if a.classes else cl[a.class_from:]
        lo, hi = (int(v) for v in a.k.split(","))
        st = {}
        import time
        t0 = time.time()
        hops = list(TG.scan_label(line, (a.j, Fraction(a.c)), cl, (lo, hi), a.upper, a.emax, a.maxnodes, a.budget, st,
                                  engine=a.engine, procs=a.procs, kind="P" if a.paired else "J"))
        dt = time.time() - t0
        print("# %d hops; %s cells (%d truncated by maxnodes), %s nodes; window %s (classes %d, k %d..%d); %.0fs, %.0f cells/s, engine %s, procs %d" % (
            len(hops), st["cells"], st["trunc"], st["nodes"], "finished" if st["done"] else "CUT by the time budget", len(cl), lo, hi,
            dt, st["cells"] / max(dt, 1e-9), a.engine, a.procs), flush=True)
        for h in hops:
            print("k=%d xw=%d %s -> %s e_dom=%d" % (h.k, h.xw, TN.lab_str(h.lo), TN.lab_str(h.up), h.dom[0]))
        if a.out:
            import os
            old = TN.load_pool(a.out) if os.path.exists(a.out) else []
            TN.save_pool(old + hops, a.out)
        return 0
    if a.cmd == "ternary-gen":
        import time
        from . import ternary as TN, ternary_gen as TG
        line = TN.Line(config.parse_int(a.A), config.parse_int(a.S))
        cls = tuple(int(v) for v in a.cls.split(","))
        st, t0 = {}, time.time()
        res = TG.gen_cell(line, (a.j, Fraction(a.c)), cls, a.k, a.o, a.emax, a.maxnodes, stats=st, upper=a.upper)
        dt = time.time() - t0
        for h in res:
            print("xw=%d lower %s upper %s e_dom %d nh %d" % (h.xw, TN.lab_str(h.lo), TN.lab_str(h.up), h.dom[0], h.dom[1]))
        print("# %d hops, %d nodes (%.0f nodes/s), truncated %s, %.2fs" % (len(res), st["nodes"], st["nodes"] / max(dt, 1e-9),
                                                                     st.get("truncated"), dt))
        return 0
    if a.cmd == "compile":
        print(forest.compile_c(force=True) or "no C compiler")
        return 0
    ap.print_help()
    return 0




def _pairs(a):
    from . import pairs
    if a.replay:
        src, rows = pairs.read_tsv(a.replay)
        if src is None:
            print("no '# source' header in %s" % a.replay)
            return 1
        rep = pairs.replay(src, rows, perturb=a.perturb)
        for r in rep["report"]:
            print("%s clock %d %s identity %s integers %d/%d%s" % (r["kind"], r["clock"], "ok" if r["ok"] else "FAIL", r["identity"],
                  r["integers"], rep["samples"], ("  perturb broken: %s" % r["perturb_broken"]) if r["perturb_broken"] else ""))
        print("replay: %d callers, %d failures" % (rep["callers"], rep["failures"]))
        return 1 if rep["failures"] else 0
    if not (a.S0 and a.S1 and a.clock):
        print("need --S0, --S1 and --clock (or --replay)")
        return 2
    sub = tuple(int(x) for x in a.sub.split(","))
    src = pairs.Source(config.parse_int(a.S0), config.parse_int(a.S1), a.clock, sub)
    rows, sm = pairs.census(src, pairs.parse_bound(a.c, a.e), a.max_clock, a.budget, pairs.parse_residue(a.residue), a.engine,
                            tuple(a.kinds.upper()), a.omax_drop)
    if a.out:
        pairs.write_tsv(a.out, src, rows, sm)
    else:
        pairs.write_tsv("/dev/stdout", src, rows, sm)
    if a.summary:
        with open(a.summary, "w") as fh:
            json.dump(sm, fh, indent=1)
    print(json.dumps(sm), file=sys.stderr)
    return 0 if sm["complete"] else 3


if __name__ == "__main__":
    sys.exit(main())
