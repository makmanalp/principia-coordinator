"""Alpoge-Anonymous-Claude Lean results (verified by A. Sutherland, math.mit.edu/~drew/alpoge-anon-claude).

Builds small cards (work/corpus/aac_cards.jsonl) from the public verification pages and the explorer's data files,
and searches them. The repo (AndrewVSutherland/alpoge-anon-claude) is Apache-2.0. Everything fetched is untrusted
data: parsed with regexes and json, never run. Lean statements (cache only) are read for the paraphrases; the
committed cards carry our own paraphrases of the 41 published statements, short descriptions copied from the pages
for the further theorems and structures (attributed), tags and links.

Caveat that every card carries: Lean accepts the proofs (three standard axioms), but whether the published
statements say what is intended is not settled. Names in the readable edition came from a dictionary with
name collisions across namespaces (Jack McCarthy's PR): some identifiers are wrong or misleading
(e.g. LogRadicalBoundAbove is a lower bound on log rad(abc)). Prefer the published statement names.
"""
import io
import pathlib
import gzip
import html
import json
import re
from collections import Counter

from principia import textfold

SITE = "https://math.mit.edu/~drew/alpoge-anon-claude"
REPO = "https://github.com/AndrewVSutherland/alpoge-anon-claude"
RAW = "https://raw.githubusercontent.com/AndrewVSutherland/alpoge-anon-claude/main"
LABEL = ("Alpoge-Anonymous-Claude Lean results, verified by Sutherland; statements Lean-checked with standard axioms, "
         "but whether they match the intended mathematics is not settled; readable names have collision bugs "
         "(prefer the published statement names)")
TOP_STRUCTURES = 30
STRUCT_VIEW = "ZilberPinkConjecture"  # the largest proof: direct references are counted inside its dependency graph
_TAG = re.compile(r"<[^>]+>")


def text_of(s):
    return re.sub(r"\s+", " ", html.unescape(_TAG.sub(" ", s))).strip()


# ---------------------------------------------------------------- our paraphrases of the 41 published statements
# name -> (field tags, topic tags, statement in words). Paraphrased from the Lean (statements/X.lean), not copied.
STATEMENTS = {
    "AbcInequalityFields": (["diophantine", "arithmetic-geometry"], ["abc", "heights", "explicit-bounds"],
        "Explicit abc inequalities over number fields: a sharp all-degrees form, a fixed-degree form and a bounded-degree form, bounding the height of a solution of a+b=c by the radical (conductor) with explicit constants."),
    "AbcInequalityRationals": (["diophantine"], ["abc", "explicit-bounds", "tower-bounds"],
        "Explicit abc over Q: for every n, the inequality with exponent 1/(n+1) holds with a constant given by a tower of exponentials in n (tower 3 (12n+90)); the effective version of abc with epsilon = 1/(n+1)."),
    "AbcInequalityRelative": (["diophantine", "arithmetic-geometry"], ["abc", "heights", "explicit-bounds"],
        "Relative abc over number fields in two forms (a relative form and an all-degrees form): height of a solution bounded by the radical with explicit dependence on the field."),
    "ArtinHolomorphy": (["analytic-NT"], ["l-functions"],
        "Artin's conjecture: Artin L-functions of nontrivial irreducible representations are entire (holomorphic)."),
    "BogomolovMiyaokaYau": (["algebraic-geometry", "arithmetic-geometry"], ["heights", "explicit-bounds"],
        "Parshin-style setting: effective identities and computable bounds for sections, degrees, nodes and fibres of a family of curves over a scheme, with global models, as input for Bogomolov-Miyaoka-Yau-type height inequalities."),
    "BombieriLangConjecture": (["arithmetic-geometry", "diophantine"], ["heights", "finiteness"],
        "Bombieri-Lang type results: a bound for rational points on varieties of general type (BombieriLangBound) and a Lang-Vojta finiteness statement (LangVojtaFiniteness)."),
    "BombieriLangHeights": (["arithmetic-geometry", "diophantine"], ["heights", "explicit-bounds"],
        "Bombieri-Lang with explicit heights: height bounds for points off a proper closed subset, in three forms (from equations, with forms, explicitly computed)."),
    "BombieriLangHypersurface": (["arithmetic-geometry", "diophantine"], ["heights", "hypersurfaces"],
        "Bombieri-Lang for hypersurfaces: height bounds for points of hypersurfaces of large degree, from equations and with forms, with sized data existing."),
    "ClassGroupsAndFields": (["algebraic-NT", "analytic-NT"], ["explicit-bounds", "tower-bounds"],
        "Counting number fields and class groups with explicit constants: bounds on the count of fields, with constants built from five and six stacked exponentials."),
    "DedekindConjecture": (["analytic-NT", "algebraic-NT"], ["l-functions", "zeta-functions"],
        "Dedekind zeta quotients: for number fields K in L the quotient zeta_L/zeta_K is entire (Dedekind conjecture), proved in a quotient form and a compositum form."),
    "EffectiveFaltings": (["arithmetic-geometry", "diophantine"], ["effective", "explicit-bounds", "heights"],
        "Effective Faltings (Mordell): explicit height bound for rational points on curves of genus at least 2 and on subvarieties of abelian varieties, with addition laws on abelian varieties existing."),
    "EffectiveFaltingsCosets": (["arithmetic-geometry", "diophantine"], ["effective", "explicit-bounds", "ackermann-bounds"],
        "Effective Faltings for cosets: explicit bounds for points on subvarieties of abelian varieties (Vojta constant), with Ackermann-sized constants and a cut-out-in-weight form."),
    "EffectiveMordell": (["arithmetic-geometry", "diophantine"], ["effective", "heights", "explicit-bounds"],
        "Effective Mordell: explicit height bounds for rational points on plane curves and smooth curves of genus at least 2 over number fields, plus a joint statement depending on degree and field."),
    "EffectiveMordellSharp": (["arithmetic-geometry", "diophantine"], ["effective", "heights", "explicit-bounds"],
        "Sharp effective Mordell: height bounds for rational points on curves of genus at least 2 with sharp dependence on the curve, in a special case and for all degrees."),
    "EffectiveRidout": (["diophantine"], ["effective", "diophantine-approximation", "explicit-bounds"],
        "Effective Ridout (p-adic Roth) theorem: explicit threshold for rational approximation of an algebraic number by rationals with S-restricted denominators, explicit in the polynomial's coefficient size and degree."),
    "EffectiveRoth": (["diophantine"], ["effective", "diophantine-approximation", "roth", "irrationality-measure", "explicit-bounds"],
        "Effective Roth: for an algebraic irrational, an explicit threshold beyond which |alpha - p/q| > q^(-2-eps); an effective irrationality measure of exponent 2+eps."),
    "EffectiveShafarevich": (["arithmetic-geometry", "diophantine"], ["effective", "ackermann-bounds", "explicit-bounds"],
        "Effective Shafarevich for curves: curves of genus at least 2 with good reduction outside S have a model of bounded size, bound ack 28 (b+5)."),
    "EffectiveSubspace": (["diophantine"], ["effective", "subspace-theorem", "diophantine-approximation", "explicit-bounds"],
        "Effective Schmidt subspace theorem: solutions of a system of linear forms inequality lie in an explicit finite union of proper subspaces (hyperplane form with a single explicit bound). Adjacent, not stated by the source: the subspace theorem is the standard tool behind finiteness for S-unit equations; check whether the Lean statement reaches that."),
    "ErdosSzemeredi": (["combinatorics", "additive-combinatorics"], ["sum-product", "explicit-bounds"],
        "Erdos-Szemeredi sum-product: explicit-constant sum-product bounds for three sets and for many-term sums and products."),
    "ExtendedRiemannHypothesis": (["analytic-NT"], ["l-functions", "zeta-functions", "riemann-hypothesis"],
        "The Riemann hypothesis for every Dedekind zeta function of a number field: (s-1)zeta_K(s) extends to an entire function Z and Z(s)=0 with Re s>0 forces Re s = 1/2."),
    "FourTermEquation": (["diophantine", "arithmetic-geometry"], ["abc", "heights", "effective", "explicit-bounds", "exponential-diophantine"],
        "Four-term equation c1 x1^N + ... + c4 x4^N = 0 over a number field (N>=7, N != 8): solutions with no two terms cancelling have an explicit height bound in terms of c, the field's discriminant and degree."),
    "FueterPolyaConjecture": (["algebraic-NT", "diophantine"], ["polynomial-values", "explicit-bounds"],
        "Fueter-Polya: no quadratic polynomial gives a bijection from pairs of integers (or rationals) to the integers beyond the Cantor polynomials, in an integer and a rational case."),
    "FueterPolyaExplicit": (["diophantine"], ["explicit-bounds", "tower-bounds", "exponential-diophantine"],
        "Explicit injectivity: for odd n beyond a tower of six exponentials above 421, (p,q) -> p^n + 3 q^n is injective on Q x Q."),
    "HeightConjecture": (["arithmetic-geometry"], ["heights", "ackermann-bounds", "explicit-bounds"],
        "Stable heights of semi-abelian varieties and Neron heights on duals bounded by ack 28 (g+n+d+5), with degree stability and sharp slope statements."),
    "LangSilvermanConjecture": (["dynamics", "arithmetic-geometry"], ["heights", "canonical-heights", "explicit-bounds"],
        "Lang-Silverman on canonical heights: polynomial lower bound on canonical heights of non-preperiodic points, over ground fields, with a height gap."),
    "MordellPlaneCurves": (["diophantine", "arithmetic-geometry"], ["effective", "heights", "explicit-bounds"],
        "Mordell for plane curves: explicit bound on the maximal height of rational points on a smooth plane curve of degree at least 4."),
    "PolynomialValues": (["diophantine", "algebraic-NT"], ["polynomial-values", "explicit-bounds"],
        "Values of polynomials: few distinct values of a polynomial on boxes (FewValues) and a sector-by-sector description (Sectors)."),
    "SerreUniformityQuestion": (["arithmetic-geometry", "diophantine"], ["galois-representations", "tower-bounds"],
        "Serre's uniformity question: image of Galois on torsion of elliptic curves is large above explicit bounds (towers of exponentials), in strong and rational forms."),
    "ShafarevichVarieties": (["arithmetic-geometry"], ["effective", "finiteness"],
        "Shafarevich-type finiteness for hypersurfaces and varieties with good reduction outside a finite set of primes, with explicit bounds."),
    "SharpMordellConjecture": (["arithmetic-geometry", "diophantine"], ["effective", "heights", "ackermann-bounds", "explicit-bounds"],
        "Sharp effective Mordell: explicit inequalities for rational points on curves of genus at least 2 and on subvarieties of abelian varieties, comparisons, Ackermann bounds, families and rings."),
    "SkolemPositivity": (["diophantine", "logic"], ["linear-recurrences", "positivity", "effective", "decidability", "subspace-theorem"],
        "Positivity of linear recurrence sequences: classification into positive-eventually, oscillating or tame behaviour, effective sign thresholds, decidable for order up to five and simple dominant recurrences."),
    "SkolemProblem": (["diophantine", "logic"], ["linear-recurrences", "decidability", "effective", "subspace-theorem", "explicit-bounds"],
        "Skolem problem: whether an integer linear recurrence has a zero is decidable; the zero set is an effectively computable finite set plus periodic progressions; explicit bound on the first zero."),
    "SzpiroConjecture": (["arithmetic-geometry", "diophantine"], ["abc", "heights", "explicit-bounds"],
        "Szpiro: minimal discriminant of an elliptic curve bounded by a power of its conductor, over number fields and over Q, with computable constant."),
    "SzpiroConjectureSharp": (["arithmetic-geometry", "diophantine"], ["abc", "heights", "explicit-bounds"],
        "Sharp Szpiro: minimal discriminant bounded by the conductor with exponent 6+eps, over number fields and Q."),
    "TorsionConjecture": (["arithmetic-geometry"], ["torsion", "explicit-bounds"],
        "Uniform boundedness of torsion of abelian varieties over number fields (Torsion) and a CM-field property of torsion points."),
    "UniformBombieriLang": (["arithmetic-geometry", "diophantine"], ["heights", "uniformity", "explicit-bounds"],
        "Uniform Bombieri-Lang: uniform bounds on the number of rational points off a closed subset, Lang's version and a counting version."),
    "UniformMordellCount": (["arithmetic-geometry", "diophantine"], ["uniformity", "explicit-bounds"],
        "Uniform Mordell: the number of rational points on a smooth curve of genus at least 2 is bounded in terms of the degree alone."),
    "UniformMordellCountSharp": (["arithmetic-geometry", "diophantine"], ["uniformity", "explicit-bounds", "ackermann-bounds"],
        "Sharp uniform Mordell count: explicit uniform bound on rational points of curves (a counting statement and a model statement)."),
    "VojtaConjecture": (["arithmetic-geometry", "diophantine"], ["heights", "vojta", "tower-bounds", "explicit-bounds"],
        "Vojta's inequality (explicit): explicit tower-height bound for points not on a divisor, in an explicit form and a both-degrees form."),
    "ZilberPinkConjecture": (["arithmetic-geometry", "algebraic-geometry"], ["shimura-varieties", "unlikely-intersections", "effective", "explicit-bounds"],
        "Zilber-Pink for pure and mixed Shimura varieties: atypical intersections lie in finitely many special subvarieties, with effective bounds."),
    "ZilberPinkHeights": (["arithmetic-geometry", "algebraic-geometry"], ["shimura-varieties", "unlikely-intersections", "heights", "explicit-bounds"],
        "Height bounds for Zilber-Pink: heights of models of pure and mixed Shimura varieties, any-model bounds, and heights of the special subvarieties."),
}

# keyword (lower-case substring of name+description) -> tags; applied to further theorems and structures
KEYWORDS = [
    (("abc",), ["abc"]), (("s-unit", "unit equation"), ["s-unit-mention"]),
    (("linear forms in log", "linear form in log", "baker's theorem", "baker-wustholz", "logarithmic forms"), ["linear-forms-in-logs"]), (("height",), ["heights"]),
    (("effective", "explicit"), ["explicit-bounds"]), (("re:\\back \\d", "ackermann", "t_4", "tower"), ["tower-bounds"]),
    (("irrationality",), ["irrationality-measure"]), (("roth", "ridout"), ["diophantine-approximation"]),
    (("subspace",), ["subspace-theorem"]), (("exponential diophantine", "mixed exponents", "a^n + b", "aⁿ + b"), ["exponential-diophantine"]),
    (("fermat",), ["fermat-type"]), (("goormaghtigh",), ["exponential-diophantine"]), (("recurrence", "skolem"), ["linear-recurrences"]),
    (("squarefree", "power-free", "powerful", "square values", "perfect power"), ["power-values"]),
    (("preperiodic", "canonical height", "dynamic"), ["dynamics"]), (("elliptic",), ["elliptic-curves"]),
    (("zilber", "shimura"), ["shimura-varieties"]), (("l-function", "zeta", "artin"), ["l-functions"]),
    (("decidab", "definable", "computable"), ["decidability"]), (("rational distance", "erdos-ulam", "erdos–ulam"), ["rational-distances"]),
    (("integral point",), ["integral-points"]), (("frey", "mazur"), ["galois-representations"]),
    (("primitive divisor",), ["primitive-divisors"]), (("octic",), ["diophantine"]),
]
FIELD_BY_PROJECT = {"01": ["arithmetic-geometry", "dynamics"], "03": ["diophantine"], "05": ["arithmetic-geometry"],
                    "07": ["algebraic-NT"], "08": ["arithmetic-geometry"], "11": ["diophantine"], "12": ["diophantine"],
                    "14": ["analytic-NT"], "15": ["algebraic-geometry", "arithmetic-geometry"]}
FIELD_BY_PATH = [("Dynamics", "dynamics"), ("Shimura", "algebraic-geometry"), ("Framework", "framework"),
                 ("Gaussian", "analytic-NT"), ("Roth", "diophantine"), ("Height", "arithmetic-geometry"),
                 ("Abc", "diophantine"), ("Lattice", "algebraic-geometry"), ("Submodule", "framework")]


def keyword_tags(text):
    lo = " " + text.lower() + " "
    out = []
    for keys, tags in KEYWORDS:
        if any((re.search(k[3:], lo) if k.startswith("re:") else k in lo) for k in keys):
            out += [t for t in tags if t not in out]
    return out


def uniq(*lists):
    out = []
    for l in lists:
        out += [x for x in l if x not in out]
    return out


# ---------------------------------------------------------------- parsers
def parse_main(page):
    """Main page -> (statements [{n, name, proved_as: [[name, project]]}], projects {NN: slug})."""
    i = page.find("The 41 statements")
    j = page.find("<h2", i + 20)
    stmts = []
    for row in re.findall(r"<tr>(.*?)</tr>", page[i:j], re.S):
        m = re.search(r'statements/(\w+)\.lean"><code class="name">', row)
        if not m:
            continue
        proj = re.findall(r"projects/(\d\d)-[\w-]+/index\.html#(\w+)Proved", row)
        parts = re.findall(r"<code>([\w.]+)</code></a>", row)
        stmts.append({"name": m.group(1), "n": int(re.match(r"<td>(\d+)", row).group(1)) if re.match(r"<td>(\d+)", row) else 0,
                      "parts": parts, "projects": sorted({p for p, _ in proj})})
    projects = {nn: slug for slug, nn in re.findall(r'projects/((\d\d)-[\w-]+)/index\.html">', page)}
    return stmts, projects


def parse_further(page):
    """Further-theorems page -> records [{name, project, source_name, explore, description, lines}]."""
    out = []
    proj = None
    pos = [(m.start(), m.group(1)) for m in re.finditer(r'<h2 id="(\d\d-[\w-]+)">', page)]
    for m in re.finditer(r"<tr>(<td><a href=\"[^\"]*further/statements/(\w+)\.lean\".*?)</tr>", page, re.S):
        cells = re.findall(r"<td>(.*?)</td>", m.group(1), re.S)
        if len(cells) < 3:
            continue
        for s, p in pos:
            if s < m.start():
                proj = p
        src = re.search(r"in the source: .*?<code>([^<]+)</code>", cells[0], re.S)
        exp = re.search(r'href="\.\./explorer/(explore\.html[^"]+)"', cells[0])
        out.append({"name": m.group(2), "project": proj, "source_name": src.group(1) if src else "",
                    "explore": exp.group(1).replace("&amp;", "&") if exp else "",
                    "description": text_of(cells[1]), "lines": int(re.sub(r"\D", "", text_of(cells[2])) or 0)})
    return out


def parse_bridges(page):
    """Bridges page -> {file: {"file", "hypotheses": [names], "decls": [{decl, note, kind}]}}."""
    files, cur = {}, None
    i = page.find("<table")
    for row in re.findall(r"<tr>(.*?)</tr>", page[i:], re.S):
        cells = re.findall(r"<td>(.*?)</td>", row, re.S)
        if len(cells) < 5:
            continue
        f = re.search(r'<a href="(\w+\.lean)">', cells[0])
        if f:
            cur = files.setdefault(f.group(1), {"file": f.group(1), "hypotheses": [], "decls": []})
        if cur is None:
            continue
        hyp = text_of(cells[2])
        decl = re.search(r"<code>([^<]+)</code>", cells[3])
        stamp = re.search(r'class="stamp">([^<]*)', cells[3])
        what = text_of(cells[4])
        if hyp not in cur["hypotheses"]:
            cur["hypotheses"].append(hyp)
        cur["decls"].append({"decl": decl.group(1) if decl else "", "note": stamp.group(1).strip() if stamp else "",
                             "kind": what[:120]})
    return files


def popcount_bits(h):
    return [k for k in range(64) if (int(h or "0", 16) >> k) & 1]


def rank_structures(graph, atlas, top=TOP_STRUCTURES, names=None):
    """Top structures/classes/inductives of one view's dependency graph by number of declarations that reference
    them directly. graph: explorer views/<id>/graph.json; atlas: data/atlas.json (views + files with use masks)."""
    indeg = Counter()
    for dd in graph["deps"]:
        for j in range(0, len(dd), 2):
            indeg[dd[j]] += 1
    views = atlas["views"]
    use = {f[0]: f[3] for f in atlas["files"]}
    kinds = graph["kinds"]
    out = []
    for i, c in indeg.most_common():
        if kinds[graph["kind"][i]] not in ("structure", "class", "inductive"):
            continue
        nm = graph["name"][i]
        if "InProof" in nm or re.search(r"_\d+(\.|$)", nm):
            continue  # auto-generated helper structures of the machine-made names
        path = graph["files"][graph["file"][i]]["path"]
        bits = popcount_bits(use.get(path))
        bases = sorted({views[b]["base"] for b in bits if b < len(views)})
        d = (names or {}).get(nm)
        out.append({"name": nm, "kind": kinds[graph["kind"][i]], "refs": c, "path": path, "proofs": len(bits),
                    "statements": bases, "described": d[2] if d and len(d) > 2 else "", "tusers": graph["tusers"][i]})
        if len(out) >= top:
            break
    return out


# ---------------------------------------------------------------- cards
def _links(**kw):
    return {k: v for k, v in kw.items() if v}


def build_cards(main, further, bridges, structures, projects=None, stmt_text=None):
    """All card dicts. main/further/bridges/structures: outputs of the parsers above."""
    cards = []
    pname = lambda nn: (projects or {}).get(nn, nn)
    for s in main:
        name = s["name"]
        fields, topics, words = STATEMENTS.get(name, ([], [], ""))
        base = words or f"Published statement {name}; see the Lean file."
        tags = uniq(topics, keyword_tags(name + " " + base))
        pr = [pname(p) for p in s.get("projects", [])]
        cards.append({
            "id": f"aac:statement:{name}", "kind": "statement", "name": name, "project": pr[0] if pr else "",
            "statement": base, "parts": s.get("parts", []), "uses": [], "fields": fields, "tags": tags,
            "n": s.get("n"), "links": _links(page=f"{SITE}/index.html#statements",
                                             statement=f"{REPO}/blob/main/statements/{name}.lean",
                                             explorer=f"{SITE}/explorer/explore.html?s={name}")})
    stmt_names = {c["name"] for c in cards}  # noqa: F841
    bridge_of = {}
    for f in bridges.values():
        for h in f["hypotheses"]:
            bridge_of.setdefault(h, []).append(f["file"])
    for r in further:
        name = r["name"]
        nn = (r["project"] or "")[:2]
        text = name + " " + r["description"] + " " + r["source_name"]
        tags = keyword_tags(text)
        if name in bridge_of:
            tags = uniq(tags, ["formal-conjectures-bridge"])
        cards.append({
            "id": f"aac:further:{name}", "kind": "further", "name": name, "project": r["project"] or "",
            "statement": r["description"][:420], "source_name": r["source_name"], "uses": [],
            "fields": uniq(FIELD_BY_PROJECT.get(nn, []), [t for t in tags if t in ("dynamics", "decidability")]),
            "tags": tags, "lines": r["lines"],
            "links": _links(page=f"{SITE}/further/index.html#{name}", statement=f"{REPO}/blob/main/further/statements/{name}.lean",
                            explorer=f"{SITE}/explorer/{r['explore']}" if r["explore"] else "",
                            bridge=[f"{SITE}/bridges/{b}" for b in bridge_of.get(name, [])] or "")})
    for s in structures:
        short = s["name"].rsplit(".", 1)[-1]  # noqa: F841
        desc = s.get("described") or f"Lean {s['kind']} {s['name']} in {s['path']} (no written description in the explorer)."
        tags = uniq(["structure", "shared-framework"], keyword_tags(s["name"]))
        fields = uniq([f for k, f in FIELD_BY_PATH if k.lower() in s["path"].lower() or k.lower() in s["name"].lower()])
        cards.append({
            "id": f"aac:structure:{s['name']}", "kind": "structure", "name": s["name"], "project": "all",
            "statement": desc[:480], "refs": s["refs"], "proofs": s["proofs"], "uses": [],
            "used_by_statements": s["statements"], "path": s["path"], "fields": fields, "tags": tags,
            "note": f"{s['refs']} declarations of the {STRUCT_VIEW} proof refer to it directly; its file is used by "
                    f"{s['proofs']} of 56 proof files ({s['kind']}; readable names may be misleading)",
            "links": _links(explorer=f"{SITE}/explorer/explore.html?s={STRUCT_VIEW}#d={s['name']}",
                            atlas=f"{SITE}/explorer/atlas.html")})
    for f in bridges.values():
        decls = [d["decl"] for d in f["decls"] if d["decl"]]
        cards.append({
            "id": f"aac:bridge:{f['file'][:-5]}", "kind": "bridge", "name": f["file"], "project": "further",
            "statement": "Bridge from further theorem(s) " + ", ".join(f["hypotheses"]) + " to Formal Conjectures declaration(s) "
                         + ", ".join(decls[:6]) + ("; " + f["decls"][0]["note"] if f["decls"] and f["decls"][0]["note"] else "")
                         + ". Relates statements; checks no proof.",
            "uses": f["hypotheses"], "fields": [], "tags": uniq(["formal-conjectures-bridge"], keyword_tags(" ".join(decls + f["hypotheses"]))),
            "links": _links(page=f"{SITE}/bridges/index.html", file=f"{SITE}/bridges/{f['file']}")})
    return cards


def card_text(c):
    return textfold.index_text(" ".join([c["name"], c["name"].replace(".", " "), c.get("statement", ""), " ".join(c.get("tags", [])),
                     " ".join(c.get("fields", [])), c.get("project", ""), c.get("source_name", ""),
                     " ".join(c.get("uses", [])), " ".join(c.get("parts", []))]))



def search_cards(cards, terms, need, kind=None, n=8):
    """Rank cards by term hits (name 3, tag 2, field 1, text sqrt-count); kind: statement|further|structure|bridge."""
    scored = []
    for c in cards:
        if kind and c["kind"] != kind:
            continue
        body = card_text(c)
        nm, tg = textfold.index_text(c["name"]), textfold.index_text(" ".join(c.get("tags", [])))
        found = {t for t in terms if textfold.has(t, body)}
        if len(found) < need:
            continue
        sc = sum((3 if textfold.has(t, nm) else 0) + (2 if textfold.has(t, tg) else 0) + min(textfold.count(t, body), 5) ** 0.5 for t in found)
        sc += {"statement": 1.0, "further": 0.5}.get(c["kind"], 0) + (min(c.get("refs", 0), 10000) / 20000 if c["kind"] == "structure" else 0)
        scored.append((-len(found), -sc, c["id"], c))
    scored.sort(key=lambda x: x[:3])
    return [x[3] for x in scored[:n]]


def write_cards(cards, path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as f:
        for c in cards:
            f.write(json.dumps(c, ensure_ascii=False, sort_keys=True) + "\n")


def read_cards(path):
    try:
        return [json.loads(l) for l in io.StringIO(pathlib.Path(path).read_text()) if l.strip()]
    except OSError:
        return []


def gunzip_json(b):
    return json.loads(gzip.decompress(b)) if b[:2] == b"\x1f\x8b" else json.loads(b)
