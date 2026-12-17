"""Sources that shell out to the authenticated `gh` CLI (code search or repository search).

All of them draw on one shared GitHub budget per bucket (code search 10/min, search 30/min, core by
`gh api rate_limit`) in log/lit_cache/gh_budget.json under a file lock, so parallel workers share it. Spent: skipped
as rate-limited, never retried (--slow waits for a reset within 90 s).
"""
from principia.litsrc.base import LiveApi


class _Gh(LiveApi):
    family = "gh-cli"
    trust = "unreviewed"


class Gh(_Gh):
    """GitHub code search (`gh search code`): needs `--repo OWNER/REPO` or `--owner O`, optional `--ext lean`. Paced
    6.5 s (code search allows 10/min). Third-party code: untrusted data, never run it."""
    name, host = "gh", "gh"
    holds = "code fragments in GitHub repos"
    record_kinds = ("formal/file",)
    in_all = "no"


class Ghrepo(_Gh):
    """GitHub repository search (`gh api search/repositories`, carries topics): `--owner`, `--topic`, `--lang`,
    `--sort stars|updated`. One line per repo; license `NO LICENSE` flagged. Descriptions and topics are untrusted."""
    name, host = "ghrepo", "ghrepo"
    holds = "GitHub repositories (stars, licence, topics, description)"
    record_kinds = ("formal/repo",)
    in_all = "always"


class Tc(_Gh):
    """Tau Ceti: `gh --owner TauCetiProject --ext lean` (AI-authored Lean on Mathlib, human-reviewed roadmaps). No
    clone; one code-search call per `lit all`."""
    name, host = "tc", "gh"
    holds = "Tau Ceti Lean code"
    record_kinds, trust = ("formal/file",), "ai-written (reviewed roadmaps)"
    in_all = "always"


class Axiom(_Gh):
    """AxiomMath org: `gh --owner AxiomMath --ext lean` (AxiomProver-assisted Lean, comparator-checked). One
    code-search call per `lit all`. The Stacks formalization (AxiomMath/Stacks) is searched offline by `stacks`."""
    name, host = "axiom", "gh"
    holds = "AxiomMath Lean code"
    record_kinds, trust = ("formal/file",), "lean-claimed"
    in_all = "always"


SOURCES = [Gh, Ghrepo, Tc, Axiom]
