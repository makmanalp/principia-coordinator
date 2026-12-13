"""principia affine: 2-adic affine forests from a ray config.

  principia affine run CONFIG --out DIR [--jobs N] [--P BITS] [--engine auto|c|py] [--no-replay]
        pool -> price re-check -> labels -> forest -> replay -> tiling -> R_d -> manifest (see principia/affine/README.md)
  principia affine replay CONFIG DIR      independent plain-integer replay of DIR/wit.txt (writes DIR/used.tsv)
  principia affine rd DIR [--classes F]   R_d table from DIR/leaves.txt (or a leaf file)
  principia affine manifest DIR [--config CONFIG]   write DIR/manifest.json (sha256 of every file)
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

from . import checks, config, contacts, forest, pools, ray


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
    p = sub.add_parser("contacts", help="first-contact template counts")
    p.add_argument("--depth", type=int, default=10)
    p = sub.add_parser("pool", help="pool only")
    p.add_argument("config")
    p.add_argument("--out", required=True)
    sub.add_parser("compile", help="compile the C core")
    a = ap.parse_args(argv)
    if a.cmd == "run":
        cfg = config.load(a.config)
        s = ray.run(cfg, a.out, jobs=a.jobs, P=a.P, engine=a.engine, do_replay=not a.no_replay)
        return 0 if not s["open"] else 3
    if a.cmd == "replay":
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
