"""Stacks Project (stacks.math.columbia.edu, de Jong et al., GFDL) joined with the AxiomMath/Stacks Lean formalization.

One card per Stacks tag (work/corpus/stacks_cards.jsonl). Sources, all untrusted data (parsed, never built or run):
  github.com/stacks/stacks-project   tags/tags (`TAG,label`) and the chapter .tex files (statement text)
  github.com/AxiomMath/Stacks        `@[stacks TAG "comment"]` attributes (Apache-2.0): StacksCore = human-reviewed,
                                     StacksFrontier = AI-written, unreviewed; per-file git history (blobless clone)
Tarballs are streamed (nothing is written to disk but the cards and a small cache); the Lean repo is ~400 MB compressed.
"""
import io
import pathlib
import hashlib
import json
import re
import bisect
import tarfile

from principia import textfold

SP_REPO = "https://github.com/stacks/stacks-project"
AX_REPO = "https://github.com/AxiomMath/Stacks"
TAG_URL = "https://stacks.math.columbia.edu/tag/"
LABEL = ("Stacks Project (de Jong et al., GFDL) with AxiomMath Lean formalization; Core = human-reviewed, "
         "Frontier = AI-written, unreviewed")
TYPES = ("lemma", "theorem", "proposition", "definition", "remark", "remarks", "example", "exercise", "section",
         "subsection", "equation", "item", "situation")
KEEP_TYPES = {"lemma", "theorem", "proposition", "definition", "section"}  # committed even when not formalized
STMT_SHORT = 300

# ---------------------------------------------------------------- chapter -> coarse field
FIELD_RULES = [  # first match on the chapter name wins
    ("etale-cohomology|proetale|pione|more-etale|^etale$|weil", "etale cohomology"),
    ("crystalline|derham|dpa|^trace$", "cohomology theories"),
    ("sites|cohomology|local-cohomology|hypercovering|injectives|homology|derived|^dga|^sdga|duality|dualizing|perfect", "homological algebra / cohomology"),
    ("^stacks|^artin|^quot|moduli|^groupoids|more-groupoids|bootstrap|criteria|equiv", "algebraic stacks"),
    ("^spaces|decent-spaces", "algebraic spaces"),
    ("^chow|intersection|relative-cycles|^pic$|divisors", "intersection theory / Chow groups"),
    ("^algebra$|more-algebra|^fields$|^brauer$|^discriminant$|^adequate$|^examples$|^algebraization$|restricted|formal-defos|^defos|^cotangent|^smoothing|^resolve", "commutative algebra / deformation theory"),
    ("categories|^sets$|^topology$|^simplicial$|^sheaves$|^modules$|^descent$|^topologies$|^functors$", "foundations / categories"),
    ("^curves$|varieties|^weil$", "curves and varieties"),
    ("^schemes$|morphisms|^properties$|^limits$|^constructions$|^coherent$|^flat$|^formal-spaces$|^examples-", "schemes"),
]
FIELD_RULES = [(re.compile(p), f) for p, f in FIELD_RULES]


def field_of(chapter):
    for rx, f in FIELD_RULES:
        if rx.search(chapter):
            return f
    return "other (introductory / book structure)" if chapter.startswith(("book-part", "guide", "desirables", "conventions", "introduction", "coding", "fdl", "obsolete")) else "schemes and general"


# ---------------------------------------------------------------- tags, tex
def parse_tags(text, chapters):
    """`TAG,label` lines -> [(tag, chapter, type, label_rest, label)]; chapter = longest .tex stem prefix."""
    chs = sorted(chapters, key=len, reverse=True)
    out = []
    for line in text.splitlines():
        if not line or line.startswith("#") or "," not in line:
            continue
        tag, label = line.strip().split(",", 1)
        ch = next((c for c in chs if label.startswith(c + "-")), None)
        if ch is None:
            ch, rest = label.split("-", 1)[0], label.split("-", 1)[-1]
        else:
            rest = label[len(ch) + 1:]
        ty, _, name = rest.partition("-")
        out.append((tag, ch, ty if ty in TYPES else "other", rest if ty not in TYPES else name or rest, label))
    return out


_MACROS = {r"\otimes": "⊗", r"\to": "→", r"\longrightarrow": "→", r"\mapsto": "↦", r"\cong": "≅", r"\subset": "⊂", r"\subseteq": "⊆",
           r"\leq": "≤", r"\geq": "≥", r"\ldots": "...", r"\cdots": "...", r"\infty": "∞", r"\mathcal": "", r"\mathbf": "",
           r"\textit": "", r"\text": "", r"\emph": "", r"\mathrm": "", r"\textbf": "", r"\ref": "", r"\cite": "", r"\proclaim": "",
           r"\Spec": "Spec", r"\Proj": "Proj", r"\Hom": "Hom", r"\Ker": "Ker", r"\Coker": "Coker", r"\Im": "Im",
           r"\Ext": "Ext", r"\Tor": "Tor", r"\mathcal{O}": "O", r"\NN": "N", r"\ZZ": "Z", r"\QQ": "Q", r"\RR": "R", r"\CC": "C",
           r"\mathbf{Z}": "Z"}


def strip_tex(s):
    """Light LaTeX -> readable text (math kept as plain-ish symbols)."""
    s = re.sub(r"(?m)(?<!\\)%.*$", "", s)
    s = re.sub(r"\\(label|index|cite)\{[^}]*\}", "", s)
    s = re.sub(r"\\begin\{(enumerate|itemize|equation|align\*?|eqnarray\*?|reflist)\}|\\end\{(enumerate|itemize|equation|align\*?|eqnarray\*?)\}", " ", s)
    s = re.sub(r"\\item\b", " -", s)
    s = re.sub(r"\\(ref|href)\{([^}]*)\}", lambda m: m.group(2).split("-", 1)[-1].replace("-", " "), s)
    for k in sorted(_MACROS, key=len, reverse=True):
        s = s.replace(k, _MACROS[k])
    s = re.sub(r"\\[A-Za-z]+\*?", lambda m: m.group(0)[1:], s)
    s = s.replace("$", "").replace("{", "").replace("}", "").replace("\\", "")
    s = re.sub(r"~", " ", s)
    return re.sub(r"\s+", " ", s).strip()


_BEGIN = re.compile(r"\\begin\{([a-z]+)\}\s*(?:\[[^\]]*\]\s*)?\\label\{([^}]+)\}")
_HEAD = re.compile(r"\\(section|subsection|subsubsection)\{((?:[^{}]|\{[^{}]*\})*)\}\s*\\label\{([^}]+)\}")
_LAB = re.compile(r"\\label\{([^}]+)\}")


def _line_index(text):
    nl = [i for i, ch in enumerate(text) if ch == "\n"]
    return lambda pos: bisect.bisect_left(nl, pos) + 1


def parse_tex(text):
    """-> {label: (env, raw statement, line)}. Environments carry their body up to \\end; sections their title;
    line = 1-based line of the \\begin / \\section in the chapter file (for source and blame links)."""
    out = {}
    ln = _line_index(text)
    for m in _BEGIN.finditer(text):
        env, lab = m.group(1), m.group(2)
        end = text.find("\\end{" + env + "}", m.end())
        out[lab] = (env, text[m.end(): end if end >= 0 else m.end() + 3000][:6000], ln(m.start()))
    for m in _HEAD.finditer(text):
        out[m.group(3)] = (m.group(1), m.group(2), ln(m.start()))
    return out


# ---------------------------------------------------------------- Lean attribute extraction (text -> records)
_TAGRE = re.compile(r"\bstacks(?:_fixed)?\s+([0-9A-Z]{4})\b")
_DECL = re.compile(r"\s*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|public)\s+|@\[[^\]]*\]\s*)*"
                   r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom|opaque|example)\b\s*([^\s:({\[]*)")
_NS = re.compile(r"^\s*(namespace|section|end)\b[ \t]*([\w.«»]*)", re.M)


def extract_decls(t, rel):
    """All `@[... stacks TAG ...]` attributes in one Lean file -> [{tag, decl, kind, module, side, comment}]."""
    if "stacks" not in t:
        return []
    mod = rel[:-5].replace("/", ".") if rel.endswith(".lean") else rel
    side = "Core" if rel.startswith("StacksCore") else "Frontier"
    ev = [(m.start(), m.group(1), m.group(2)) for m in _NS.finditer(t)]

    def ns_at(pos):
        st = []
        for s, k, n in ev:
            if s >= pos:
                break
            if k == "namespace":
                st.append(n)
            elif k == "section":
                st.append(None)
            elif st:
                st.pop()
        return ".".join(x for x in st if x)
    ln = _line_index(t)
    out, i = [], 0
    while True:
        m = t.find("@[", i)
        if m < 0:
            break
        j, d, instr = m + 2, 1, False
        while j < len(t) and d:
            c = t[j]
            if c == '"':
                instr = not instr
            elif not instr:
                d += (c == "[") - (c == "]")
            j += 1
        body, i = t[m + 2:j - 1], j
        tags = _TAGRE.findall(body) if "stacks" in body else []
        dm = _DECL.match(t, j) if tags else None
        if not dm:
            continue
        kind, name = dm.group(1), dm.group(2)
        ns = ns_at(m)
        full = name[7:] if name.startswith("_root_.") else ((ns + "." + name) if ns and name else name)
        if not name:
            full = (ns + "." if ns else "") + "«instance»"
        cm = " ".join(re.findall(r'"((?:[^"\\]|\\.)*)"', body))[:160]
        for tg in dict.fromkeys(tags):
            out.append({"tag": tg, "decl": full, "kind": kind, "module": mod, "side": side, "comment": cm, "line": ln(dm.start(1))})
    return out


def parse_history(log):
    """`git log --reverse --name-status -M100% --format=C\\t%h\\t%aI\\t%an` -> {path: {first_added, first_author, last_modified, commits, promoted_on?}}"""
    meta, cur = {}, None
    for line in log.splitlines():
        if not line:
            continue
        p = line.split("\t")
        if p[0] == "C":
            cur = (p[1], p[2][:10], p[3])
            continue
        st = p[0]
        if st.startswith("R") and len(p) >= 3:
            old, new = p[1], p[2]
            m = meta.pop(old, {"first_added": cur[1], "first_author": cur[2], "commits": 0})
            m["last_modified"], m["commits"] = cur[1], m["commits"] + 1
            if old.startswith("StacksFrontier/") and new.startswith("StacksCore/"):
                m["promoted_on"] = cur[1]
            meta[new] = m
        elif st.startswith("D"):
            meta.pop(p[1], None)
        elif len(p) >= 2:
            m = meta.setdefault(p[1], {"first_added": cur[1], "first_author": cur[2], "commits": 0})
            m["last_modified"], m["commits"] = cur[1], m["commits"] + 1
    return meta


# ---------------------------------------------------------------- cards
def module_path(mod):
    return mod.replace(".", "/") + ".lean"


def full_module(entry):
    """[decl, module-without-prefix, C|F, kind, ...] -> full module name."""
    return ("StacksCore." if entry[2] == "C" else "StacksFrontier.") + entry[1]


def gh_file(mod):
    return f"{AX_REPO}/blob/main/{module_path(mod)}"


def build_cards(tags, tex, lean, hist=None):
    """tags: parse_tags rows; tex: {chapter: {label: (env, raw)}}; lean: decl records; hist: path -> meta.
    Returns (cards for the committed file, full texts {tag: text}, all cards)."""
    by_tag = {}
    for r in lean:
        by_tag.setdefault(r["tag"], []).append(r)
    cards, full, allc = [], {}, []
    for tag, ch, ty, name, label in tags:
        env_raw = tex.get(ch, {}).get(label[len(ch) + 1:])
        text = strip_tex(env_raw[1]) if env_raw else ""
        if text:
            full[tag] = text
        decls = by_tag.get(tag, [])
        sides = sorted({d["side"] for d in decls})
        c = {"id": f"stacks:{tag}", "tag": tag, "name": label, "chapter": ch, "type": ty, "field": field_of(ch),
             "statement": text[:STMT_SHORT] + ("..." if len(text) > STMT_SHORT else "")}
        if env_raw and len(env_raw) > 2:
            c["ln"] = env_raw[2]  # line in <chapter>.tex; URLs are built at print time (links())
        if decls:
            # [decl, module without its StacksCore./StacksFrontier. prefix (see full_module), C|F, kind, line in the .lean file (0 unknown), comment?]
            c["lean"] = [[d["decl"], d["module"].split(".", 1)[1], d["side"][0], d["kind"], d.get("line", 0)]
                         + ([d["comment"][:60]] if d["comment"] else []) for d in decls][:8]
            c["n_decls"] = len(decls)
            c["status"] = "+".join(sides)
            if hist:
                hs = [hist.get(module_path(d["module"])) or {} for d in decls]
                fa = [h["first_added"] for h in hs if h.get("first_added")]
                lm = [h["last_modified"] for h in hs if h.get("last_modified")]
                pr = [h["promoted_on"] for h in hs if h.get("promoted_on")]
                if fa:
                    c["first_added"] = min(fa)
                if lm:
                    c["last_modified"] = max(lm)
                if pr:
                    c["promoted_on"] = min(pr)
        c["_keep"] = bool(decls) or ty in KEEP_TYPES
        allc.append(c)
    for c in allc:
        if c.pop("_keep"):
            cards.append(c)
    return cards, full, allc


def card_text(c):
    s = " ".join([c["tag"], c["name"].replace("-", " "), c["chapter"].replace("-", " "), c["type"], c.get("field", ""),
                  c.get("statement", ""), c.get("status", "")] + [d[0].replace(".", " ") + " " + d[0] + " " + d[1] for d in c.get("lean", [])])
    return textfold.index_text(s)


fold = textfold.fold  # accents, case, dash/apostrophe variants (shared with aac and the local grep)


def search_cards(cards, terms, need, status=None, n=8):
    """Rank: label/Lean-name hits count most; formalized (Core more) and theorem/definition-type tags get a small bonus.
    status: core|frontier|formalized|unformalized or a type (lemma, theorem, definition, section, ...)."""
    scored = []
    for c in cards:
        if status:
            if status in ("core", "frontier"):
                if status.capitalize() not in c.get("status", "").split("+"):
                    continue
            elif status == "formalized":
                if not c.get("lean"):
                    continue
            elif status == "unformalized":
                if c.get("lean"):
                    continue
            elif c["type"] != status:
                continue
        body = c.get("_t") or card_text(c)
        nm = textfold.index_text(c["name"] + " " + " ".join(d[0] for d in c.get("lean", [])))
        found = {t for t in terms if textfold.has(t, body)}
        if len(found) < need:
            continue
        sc = sum((3 if textfold.has(t, nm) else 0) + min(textfold.count(t, body), 5) ** 0.5 for t in found)
        sc += {"theorem": 0.8, "proposition": 0.6, "lemma": 0.4, "definition": 0.6}.get(c["type"], 0)
        sc += (0.6 if "Core" in c.get("status", "") else 0.3 if c.get("lean") else 0)
        scored.append((-len(found), -sc, c["id"], c))
    scored.sort(key=lambda x: x[:3])
    return [x[3] for x in scored[:n]]


# ---------------------------------------------------------------- source and blame links (built at print time)
def gh_url(repo, kind, ref, path, line=None):
    return f"{repo}/{kind}/{ref}/{path}" + (f"#L{line}" if line else "")


def links(c, meta=None):
    """{tex, tex_blame, lean: [{decl, file, line, blob, blame}]} for one card. `meta` = {sp_sha, ax_sha} from the sync;
    without it links point at HEAD / main, and cards from before line numbers were stored get no #L."""
    meta = meta or {}
    sp, ax = meta.get("sp_sha") or "HEAD", meta.get("ax_sha") or "main"
    out = {}
    if c.get("chapter"):
        f = c["chapter"] + ".tex"
        out["tex"], out["tex_blame"] = (gh_url(SP_REPO, k, sp, f, c.get("ln")) for k in ("blob", "blame"))
    ls = []
    for d in c.get("lean", []):
        ln = d[4] if len(d) > 4 and isinstance(d[4], int) and d[4] > 0 else None
        f = module_path(full_module(d))
        ls.append({"decl": d[0], "file": f, "line": ln,
                   "blob": gh_url(AX_REPO, "blob", ax, f, ln), "blame": gh_url(AX_REPO, "blame", ax, f, ln)})
    if ls:
        out["lean"] = ls
    return out


def write_cards(cards, path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as f:
        for c in sorted(cards, key=lambda c: c["tag"]):
            f.write(json.dumps(c, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")


def read_cards(path):
    try:
        return [json.loads(l) for l in io.StringIO(pathlib.Path(path).read_text()) if l.strip()]
    except OSError:
        return []


# ---------------------------------------------------------------- what's new between syncs
def snapshot(allc, full):
    """Small per-tag state: label, formalization sides, statement hash."""
    return {c["tag"]: {"l": c["name"], "s": c.get("status", ""), "h": hashlib.md5(full.get(c["tag"], "").encode()).hexdigest()[:8],
                       "n": c.get("n_decls", 0)} for c in allc}


def diff_state(old, new, cards_by_tag=None):
    """-> dict of lists of tags: new_tags, relabeled, text_changed, new_core, new_frontier, promoted (Frontier-only -> Core), lost."""
    d = {k: [] for k in ("new_tags", "relabeled", "text_changed", "new_core", "new_frontier", "promoted", "lost")}
    for t, n in new.items():
        o = old.get(t)
        if o is None:
            d["new_tags"].append(t)
        else:
            if o["l"] != n["l"]:
                d["relabeled"].append(t)
            if o["h"] != n["h"] and o["h"] != hashlib.md5(b"").hexdigest()[:8]:
                d["text_changed"].append(t)
        os_, ns = (o or {}).get("s", ""), n["s"]
        if "Core" in ns and "Core" not in os_:
            (d["promoted"] if "Frontier" in os_ else d["new_core"]).append(t)
        elif "Frontier" in ns and "Frontier" not in os_ and "Core" not in ns:
            d["new_frontier"].append(t)
    d["lost"] = [t for t, o in old.items() if o.get("s") and not new.get(t, {}).get("s")]
    return d


def new_report(d, allc_by_tag, date, first=False, limit=40):
    nc, nf, pr = len(d["new_core"]), len(d["new_frontier"]), len(d["promoted"])
    head = (f"# Stacks lit source: what's new ({date})\n\n"
            + ("Baseline sync: no earlier state to compare with.\n\n" if first else
               f"Since the last sync: {len(d['new_tags'])} new Stacks tags, {nc} newly formalized in Core, {nf} newly formalized in Frontier "
               f"(AI-written, unreviewed), {pr} promoted Frontier -> Core, {len(d['relabeled'])} relabeled, "
               f"{len(d['text_changed'])} with changed statement text, {len(d['lost'])} no longer formalized.\n\n"))
    out = [head]
    for key, title in (("promoted", "Promoted Frontier -> Core"), ("new_core", "Newly formalized in Core"),
                       ("new_tags", "New Stacks tags"), ("relabeled", "Relabeled tags"), ("new_frontier", "Newly formalized in Frontier")):
        if first or not d[key]:
            continue
        out.append(f"## {title} ({len(d[key])})\n")
        for t in d[key][:limit]:
            c = allc_by_tag.get(t, {})
            out.append(f"- [{t}]({TAG_URL}{t}) {c.get('name', '')}")
        if len(d[key]) > limit:
            out.append(f"- ... and {len(d[key]) - limit} more")
        out.append("")
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------- tarball streaming
def stream_tar(resp, handle):
    """Read a gzip tar from a file-like response, calling handle(path_without_top_dir, bytes) per regular file.
    Returns the commit sha from the pax header when present."""
    sha = ""
    with tarfile.open(fileobj=resp, mode="r|gz") as tf:
        for m in tf:
            if not sha and tf.pax_headers.get("comment"):
                sha = tf.pax_headers["comment"]
            if not m.isfile() or "/" not in m.name:
                continue
            f = tf.extractfile(m)
            if f is not None:
                handle(m.name.split("/", 1)[1], f.read())
    return sha
