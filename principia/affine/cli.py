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
  principia affine compile                compile the C core (cc -O2) and print its path
Long runs: start them with `./p jobs run <name> --owner <you> -- ./p affine run ...`.
"""
from __future__ import annotations

import argparse
import json
import os
import sys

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
    if a.cmd == "contacts":
        for d, n in enumerate(contacts.template_counts(a.depth), 1):
            print("%d\t%d" % (d, n))
        return 0
    if a.cmd == "pool":
        cfg = config.load(a.config)
        keep = ray.build_pool(cfg)
        pools.write_pool(a.out, keep, "helpers for B(t) = %d + %d t" % (cfg.A, cfg.S))
        return 0
    if a.cmd == "compile":
        print(forest.compile_c(force=True) or "no C compiler")
        return 0
    ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
