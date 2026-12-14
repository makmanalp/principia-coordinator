"""Ray configs (TOML or JSON): a new ray or family is a config, not a new script.

    name = "c"                        # output label
    A = 12795861003431698             # buyer B(t) = A + S t; integers or products like "2^29*3^16"
    S = "2^29*3^16"
    limit = 40                        # max forest depth (<= 63)
    classes = "c.classes.txt"         # optional: search only inside these cylinders ('residue bits' lines)
    [price]                           # plug-in by name (shield, unmarked, low2304, any) or "module:attr", + params
    name = "unmarked"
    E = 30
    [pool]
    source = "gen"                    # "gen" (parallel-helper generator) or a pool TSV path (receipts; .gz ok)
    centres = [0, 1, -1, -5, -17]
    near = [0, 1]
    maxbits = 77                      # optional: drop helpers whose normal-form constants reach 2^maxbits
    catalogue = ""                    # optional: catalogue TSV or ledger folder (default: shipped snapshot)
    [hull]                            # optional sieved mode (principia/affine/sieve.py; not with `classes`)
    file = "hull.txt"                 # 'residue bits' lines, or: predicate = "residues" | "module:attr", bits = 6, ...
    source = "where the hull-superset claim comes from"   # recorded as "hull soundness: assumed, source: ..."
    [forest]
    P = 0                             # cylinders t mod 2^P run in parallel and merged
    jobs = 2
    engine = "auto"                   # auto | c | py
Relative paths are read against the config file's folder.
"""
from __future__ import annotations

import json
import os
from dataclasses import dataclass, field


def parse_int(v):
    """int, or a string '2^30*3^11', '190210142896128', '2**30*3**11'."""
    if isinstance(v, int):
        return v
    out = 1
    for f in str(v).replace("**", "^").replace(" ", "").split("*"):
        b, _, e = f.partition("^")
        out *= int(b) ** (int(e) if e else 1)
    return out


@dataclass
class RayConfig:
    name: str
    A: int
    S: int
    limit: int = 40
    classes: str | None = None
    price: dict = field(default_factory=lambda: {"name": "shield"})
    pool: dict = field(default_factory=dict)
    forest: dict = field(default_factory=dict)
    hull: dict | None = None
    map: dict | None = None             # [map] table; absent = collatz (the only map the ray pipeline supports)
    base: str = "."

    def path(self, p):
        return p if p is None or os.path.isabs(p) else os.path.join(self.base, p)

    def params(self):
        """JSON-able summary for the manifest."""
        return {"name": self.name, "A": self.A, "S": self.S, "limit": self.limit, "classes": self.classes,
                "price": self.price, "pool": self.pool, "forest": self.forest}

    def load_hull(self):
        """(normalized hull, manifest meta) for a sieved config, else (None, None)."""
        if not self.hull:
            return None, None
        if self.classes:
            raise ValueError("a config has either classes or a hull, not both")
        from . import sieve
        return sieve.load(self.hull, self.path)


def from_dict(d, base="."):
    require_collatz(d)
    price = d.get("price", {"name": "shield"})
    if isinstance(price, str):
        price = {"name": price}
    return RayConfig(name=str(d.get("name", "ray")), A=parse_int(d["A"]), S=parse_int(d["S"]),
                     limit=int(d.get("limit", 40)), classes=d.get("classes") or None, price=dict(price),
                     pool=dict(d.get("pool", {})), forest=dict(d.get("forest", {})),
                     hull=dict(d["hull"]) if d.get("hull") else None, map=dict(d["map"]) if d.get("map") else None,
                     base=base)


def load_raw(path):
    if str(path).endswith(".json"):
        with open(path) as f:
            return json.load(f)
    import tomllib
    with open(path, "rb") as f:
        return tomllib.load(f)


def is_map_config(d):
    """a [grammar] table marks a generalised-map forest config (mapforest.py); otherwise a ray config."""
    return "grammar" in d


def require_collatz(d):
    """the ray pipeline (buyer arms 9B-1, shield catalogue, label graph) is 3x+1-only: refuse another [map]."""
    from . import maps
    if d.get("map") and not maps.from_config(d["map"]).is_collatz():
        raise ValueError("this ray config declares a non-default [map]: the ray pipeline (9B-1 arms, price catalogue, "
                         "C engine) is 3x+1-only; add a [grammar] table to run the generalised map forest instead")


def load(path):
    base = os.path.dirname(os.path.abspath(path))
    d = load_raw(path)
    if is_map_config(d):
        raise ValueError("%s is a map-forest config ([grammar]); use `affine run` (not a ray command)" % path)
    require_collatz(d)
    return from_dict(d, base)
