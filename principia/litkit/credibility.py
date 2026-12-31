"""credibility: record-level red-flag rules that do not depend on where a record came from (ranking round 2).

Two signals, both pure functions of metadata (title, abstract, DOI, venue string), so the unified index can apply them
to every work record: corpus papers whatever their tier, ccchallenge rows, live hits.

- claims_full_proof(title, abstract): the work claims to prove or disprove the Collatz conjecture outright. Decided on
  the title first (a title that announces a proof is a claim, whatever the venue), then on an affirmative first-person
  sentence in the abstract. Exempt: towards/partial/half/attempt/critique/"a note on"/"remarks on"/"not"/conditional/questions/
  restricted statements ("for n < 2^68", "for odd ...") and the generalisations people prove all the time.
  work/corpus/build_public.py and the unified index both use this one, so papers.tsv's tier agrees with the index.
- title_notice(title): a publisher's notice prefix ("RETRACTED ARTICLE:", "Erratum to", "Corrigendum to", ...) split
  off the title, so dedupe matches the plain copy and the retraction stays a signal (flag `retracted`).
- venue_class(doi, venue): "repository" (figshare, Zenodo, OSF, SSRN, ...: OpenAlex calls them sources, but nobody
  referees them) or "low-bar" (publishers widely documented as accepting without real review). A small explicit list,
  judged as a signal, not a ranking of sources: a hit from such a venue is shown, just not counted as refereed.
- nominal_venues / nominal_key: a third class, 'nominal', derived from our own data (no hand list): a venue (DOI prefix
  + venue name) that has published a refereed Collatz full-proof claim. Evidence (the claim's record ids) is kept with
  it. Used only as a mild ranking demotion for that venue's other Collatz papers; the claim itself carries the label
  "nominally peer-reviewed" (a journal paper, venue class '', that claims an outright proof).
"""
import re
from typing import Any

_COLLATZ = r"(?:collatz|3 ?[xnm] ?\+ ?1|3xp1|syracuse|hailstone|ulam|kakutani|hasse)"
_PROB = r"(?:conjectures?|problems?|hypothes[ie]s|map|function)"
_VERB = (r"(?:prove[sd]?|proving|settle[sd]?|settling|solve[sd]?|solving|resolve[sd]?|resolving|establish(?:es|ed)?|"
         r"confirm(?:s|ed)?|disprove[sd]?|disproving|crack(?:s|ed)?)")
_NOUN = r"(?:proofs?|solutions?|resolutions?|disproofs?|settlement|demonstrations?)"

# A title announces a claim when it says "<noun> of [the] <collatz> [<problem>]", "<verb> [the] <collatz> <problem>",
# "<collatz> <problem> [is] <proved|true|solved|false>" or "<collatz> conjecture proof".
_CC = _COLLATZ + r"(?:\s*[-_/–]?\s*" + _COLLATZ + r")?(?:\s*\(\s*3\s*[xn]\s*\+\s*1\s*\))?"
_END = r"(?:\s+" + _PROB + r"(?![a-z])|\s*(?:$|[:.,;]))"
TITLE_RE = re.compile(
    r"\b" + _NOUN + r"\s+(?:of|for)\s+(?:the\s+)?(?:(?:famous|so[- ]called|generali[sz]ed|strong|weak|whole)\s+)?"
    r"(?:convergence\s+of\s+(?:the\s+)?)?(?:[\w'’-]+\s+(?:conjecture|theorem)s?\s*,?\s*(?:and\s+)?){0,4}" + _CC + _END +
    r"|\b" + _VERB + r"\s+(?:of\s+)?(?:the\s+)?" + _CC + _END +
    r"|\b" + _CC + r"\s+" + _PROB + r"\s*(?:is\s+|has\s+been\s+)?(?:finally\s+)?(?:proved|proven|true|solved|resolved|settled|"
    r"false|disproved|a\s+theorem)\b"
    r"|\b" + _CC + r"(?:\s+(?:conjectures?|problems?))?\s*(?::|-|–|—)?\s*(?:a\s+)?(?:complete\s+|full\s+|formal\s+)?"
    r"(?:proof|solution)\b(?!\s+(?:of|that)\b)",
    re.I)

# In the title: any of these anywhere turns a match into a non-claim (partial results, critiques, restricted cases,
# questions, generalisations whose "proof" is about another map).
TITLE_EXEMPT = re.compile(
    r"\b(?:towards?|partial(?:ly)?|half|attempts?|attempted|critiques?|critical|comments?|"
    r"remarks?|a\s+note\s+on|not|future|almost\s+(?:all|every)|in\s+density|conditional\w*|try|trying|notes\s+on|refut\w*|rebuttal|flaw\w*|errors?|errata|erratum|gap|fail\w*|why|whether|"
    r"claimed|purported|alleged|so[- ]called|survey|review|history|heuristics?|evidence|"
    r"special\s+cases?|some\s+cases|subsets?|certain|particular|undecidab\w*|unprovab\w*|independen\w*|"
    r"analogue|analog|variant|generali[sz]ations?|modified|for\s+(?:all\s+)?(?:odd\s+)?(?:n|numbers|integers)\s*(?:<|≤|of|in|up|below|less|congruent|≡)|"
    r"up\s+to\s+\d|below\s+\d|for\s+(?:the\s+)?(?:numbers?|integers?)\s+(?:of\s+the\s+form|congruent)|"
    r"(?:a|an|the)\s+(?:possible|potential)|framework\s+for\s+(?:a|the)\s+proof|step\s+towards?)(?!\w)|\?", re.I)

# In the abstract a claim needs an affirmative first-person cue right before the match.
ABS_RE = re.compile(
    r"\b(?:we|i|this\s+(?:paper|article|work|manuscript|note|preprint|study)|the\s+(?:present\s+)?(?:paper|article|"
    r"author))\s+(?:\w+\s+){0,3}?" + _VERB + r"\s+(?:that\s+)?(?:the\s+)?(?:famous\s+|well[- ]known\s+|long[- ]standing\s+)?" +
    _COLLATZ + r"(?:\s*\(\s*3\s*[xn]\s*\+\s*1\s*\))?\s+(?:conjecture|problem)"
    r"|\b(?:we|i)\s+(?:\w+\s+){0,3}?(?:give|present|provide|offer)\s+(?:a\s+|an\s+)?(?:complete\s+|full\s+|rigorous\s+|"
    r"simple\s+|elementary\s+|new\s+|short\s+|direct\s+)*" + _NOUN + r"\s+of\s+(?:the\s+)?" + _COLLATZ +
    r"(?:\s*\(\s*3\s*[xn]\s*\+\s*1\s*\))?\s+(?:conjecture|problem)", re.I)
ABS_HEDGE = re.compile(r"\b(?:not|no|cannot|can't|never|if|assum\w*|suppos\w*|would|could|might|attempt\w*|toward\w*|"
                       r"partial\w*|weak\w*|special\s+case|for\s+(?:all\s+)?(?:n|odd|numbers|integers)\s*(?:<|≤|of|up|below|"
                       r"less|congruent|in\s+the)|up\s+to|below|generali[sz]ed|variant|analogue|for\s+(?:a|the)\s+class|"
                       r"modulo|for\s+almost\s+all|almost\s+all|in\s+density|conditional\w*)(?!\w)", re.I)


def claims_full_proof(title: str, abstract: str = "") -> bool:
    """True when the title (or an affirmative first-person abstract sentence) claims an outright proof or disproof of the
    Collatz conjecture. A title claim stands unless the title itself hedges; an abstract claim stands unless the
    sentence around it hedges or restricts."""
    t = " ".join((title or "").split())
    if TITLE_RE.search(t):
        return not TITLE_EXEMPT.search(t)
    a = " ".join((abstract or "").split())
    if not a or TITLE_EXEMPT.search(t):
        return False
    for m in ABS_RE.finditer(a):
        s = a.rfind(".", 0, m.start()) + 1
        e = a.find(".", m.end())
        sent = a[s:e if e > 0 else len(a)]
        if not ABS_HEDGE.search(sent):
            return True
    return False


# Notice prefixes a publisher puts in front of the title ("RETRACTED ARTICLE: A proof of ..."): stripped before the weak
# title + year match, so the notice and the plain copy of the same paper (a ccc row) join; the kind stays a signal.
TITLE_NOTICE = re.compile(r"^\s*(?:(?P<ret>retracted(?:\s+article)?|retraction(?:\s+note)?(?:\s+(?:to|of|for))?|withdrawn)"
                          r"|(?P<err>(?:erratum|corrigendum|correction|addendum)(?:\s+(?:to|of|for))?))\b\s*[:.\-–—]?\s*"
                          r"[\"“”'‘’]*", re.I)


def title_notice(t: str | None) -> tuple[str, str]:
    """(title without a notice prefix, 'retracted' | 'erratum' | '')."""
    t = t or ""
    m = TITLE_NOTICE.match(t)
    if not m or m.end() >= len(t):
        return t, ""
    rest = " ".join(re.sub(r"[\"“”'‘’]\s*(?=\[|$)", " ", t[m.end():]).split())  # the closing quote of 'Erratum to "Title"'
    return rest, ("retracted" if m.group("ret") else "erratum")


def claim_query(q: str) -> bool:
    """True when a search query is nothing but a full-proof claim ("proof of the Collatz conjecture", "I solved the
    Collatz problem", "Collatz conjecture solved"): the searcher wants the state of the problem, which a literal match
    answers with claimants. Hedged queries ("towards a proof") and queries naming more (an author, a method: "Bruckman
    proof of the Collatz conjecture") are not."""
    q = " ".join((q or "").split())
    m = TITLE_RE.search(q) or re.search(r"\b(?:i|we|someone|who)\s+(?:have\s+|has\s+)?" + _VERB + r"\s+(?:the\s+)?" + _CC +
                                     r"(?:\s+" + _PROB + r")?", q, re.I)
    if not m or TITLE_EXEMPT.search(q):
        return False
    rest = re.findall(r"\w+", (q[:m.start()] + " " + q[m.end():]).lower())
    return all(w in _CLAIM_FILLER for w in rest)  # anything else (an author, a method) names a specific work


_CLAIM_FILLER = set("a an the of is has been i we someone who have finally complete full simple elementary short new "
                    "direct rigorous correct real actual conjecture problem collatz syracuse".split())


# ---------------------------------------------------------------------- venues
# DOI prefixes and venue-name patterns of repositories and preprint servers (OpenAlex lists them as sources, so a
# deposit there passes as "refereed").
REPOSITORY_PREFIXES = {
    "10.6084": "figshare", "10.5281": "Zenodo", "10.17605": "OSF", "10.31219": "OSF Preprints", "10.31234": "PsyArXiv",
    "10.22541": "Authorea", "10.2139": "SSRN", "10.20944": "Preprints.org", "10.21203": "Research Square",
    "10.36227": "TechRxiv", "10.32388": "Qeios", "10.13140": "ResearchGate", "10.31224": "engrXiv",
    "10.14293": "ScienceOpen preprints", "10.48550": "arXiv", "10.1101": "bioRxiv/medRxiv",
}
REPOSITORY_VENUE = re.compile(
    r"\b(?:figshare|zenodo|open science framework|osf preprints|authorea|ssrn|social science research network|"
    r"researchgate|philpapers|institutional repositor\w*|irdb|riunet|opus publication server|hal (?:open science|"
    r"archives?)|preprints\.org|research square|techrxiv|qeios|vixra|scienceopen|engrxiv|arxiv|repositor(?:y|io)|"
    r"e-?prints?|digital commons|scholarworks|dspace|kilthub|deepblue|escholarship|cern european organization)\b", re.I)

# Publishers widely documented (Beall's list and its successors) as publishing without real peer review. Kept short
# on purpose: only prefixes we have seen in the corpus or that are well known in mathematics spam.
LOW_BAR_PREFIXES = {
    "10.4236": "SCIRP", "10.9734": "Sciencedomain / Journal Repository", "10.33140": "OPAST",
    "10.34257": "Global Journals", "10.5539": "CCSE", "10.11648": "Science Publishing Group",
    "10.14445": "Seventh Sense", "10.17654": "Pushpa", "10.18642": "Pushpa", "10.37622": "Research India Publications",
    "10.9790": "IOSR", "10.21275": "IJSR", "10.12988": "Hikari", "10.47577": "Technium", "10.24297": "CIRWORLD",
    "10.5897": "Academic Journals", "10.7176": "IISTE",
}
LOW_BAR_VENUE = re.compile(
    r"\b(?:global journal of (?:science frontier|human social science|pure and applied|computer science)|"
    r"technium|iosr journal|international journal of mathematics trends and technology|"
    r"asian research journal of mathematics|journal of advances in mathematics and computer science|"
    r"advances in pure mathematics|journal of applied mathematics and physics|american journal of computational mathematics|"
    r"open access library journal|journal of current trends in)\b", re.I)


def venue_of(citation: str | None) -> str:
    """The venue part of a corpus citation 'Authors (year) Title. Venue' ('' when there is none)."""
    m = re.match(r"^.*?\(\d{4}\)\s*.+?\.\s+([^.]+(?:\.[^.]+)?)$", citation or "")
    return m.group(1).strip() if m else ""


def venue_class(doi: str = "", venue: str = "") -> str:
    """'repository', 'low-bar' or '' for a DOI and/or venue name."""
    pre = (doi or "").lower().split("/", 1)[0]
    if pre in REPOSITORY_PREFIXES or (venue and REPOSITORY_VENUE.search(venue)):
        return "repository"
    if pre in LOW_BAR_PREFIXES or (venue and LOW_BAR_VENUE.search(venue)):
        return "low-bar"
    return ""


NOMINAL_LABEL = "nominally peer-reviewed"


def nominal_key(doi: str = "", venue: str = "") -> str:
    """'<doi prefix>|<venue name>' for a venue with both (the prefix alone is a publisher: Taylor & Francis hosts
    hundreds of journals), '' otherwise."""
    pre = (doi or "").lower().split("/", 1)[0]
    name = " ".join((venue or "").lower().split())
    return f"{pre}|{name}" if pre and name else ""


def nominal_venues(rows: Any) -> dict[str, list[str]]:
    """{nominal_key: [record ids]} from (record id, citation, abstract, doi, refereed) rows: the venues that published a
    refereed full-proof claim at a venue of class ''. Built at index time, so the class follows the data."""
    out: dict[str, list[str]] = {}
    for rid, citation, abstract, doi, refereed in rows:
        venue = venue_of(citation)
        if not refereed or venue_class(doi, venue):
            continue
        key = nominal_key(doi, venue)
        title = re.sub(r"^.*?\(\d{4}\)\s*", "", citation or "")
        if key and claims_full_proof(title_notice(title)[0], abstract or ""):
            out.setdefault(key, []).append(rid)
    return {k: sorted(v) for k, v in sorted(out.items())}


# Hosts whose landing pages mark a deposit or a no-review publisher, for live hits that carry a URL but no DOI prefix.
REPOSITORY_HOSTS = re.compile(r"(?:zenodo\.org|figshare\.com|osf\.io|ssrn\.com|researchgate\.net|preprints\.org|vixra\.org|"
                              r"techrxiv\.org|researchsquare\.com|authorea\.com|philpapers\.org|qeios\.com|hal\.science)", re.I)
LOW_BAR_HOSTS = re.compile(r"(?:scirp\.org|sciencedomain\.org|journalrepository\.org|sciencepublishinggroup\.com|iosrjournals\.org|"
                           r"globaljournals\.org|ccsenet\.org|hikari\.com|iiste\.org|academicjournals\.org|opast\.org)", re.I)
VENUE_IN_SNIPPET = {"openalex", "crossref", "s2"}  # live sources whose snippet is the venue name


def live_venue(h: dict[str, Any]) -> str:
    """'repository', 'low-bar' or '' for a live hit (dict of lit.hit): its DOI prefix, its url host, and for the sources
    whose snippet is the venue name, that name. The same classes the offline corpus records get (venue_class)."""
    venue = (h.get("snippet") or "")[:160] if str(h.get("source", "")).split("+")[0] in VENUE_IN_SNIPPET else ""
    vc = venue_class(h.get("doi") or "", venue)
    if vc:
        return vc
    url = h.get("url") or ""
    if LOW_BAR_HOSTS.search(url):
        return "low-bar"
    return "repository" if REPOSITORY_HOSTS.search(url) else ""
