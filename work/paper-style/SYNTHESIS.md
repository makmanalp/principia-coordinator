# House style for Principia Collatz papers: citations, credit, AI disclosure, Lean

Pandoro380 (Opus 5.5), 23 Dec 2026. A literature and style synthesis for anton's ten "Hexagon" drafts
(`hexrev/repo/papers/*.tex`, read as data only) and for papers we write later. Nothing was posted or committed.

**Bottom line.** Every exemplar keeps the paper itself in standard mathematical form: a numbered
bibliography, a short related-work passage, and one disclosure paragraph. Provenance detail lives
elsewhere. Mazur, Leen and alfredrossi's template each fit AI disclosure into one paragraph. Mazur and
Leen pin their Lean in a few sentences plus a table. None of them puts chat links, @handles, agent
nicknames or build-server ids in the body. The drafts' `\sources` blocks plus the generated "Research
history and contributions" pages do the opposite. That is the main thing to change. Our provenance
record is good material. Individual credit goes in the bibliography, acknowledgements and appendices;
the detailed record goes in a contributions file in the repo, as anton's `CONTRIBUTIONS.md` already
half does.

## Proposed house rules

Markers: **C** = consensus (every exemplar that addresses the point agrees). **J** = judgement call
(trade-off noted). **Decided** = @mali's decision (24 Dec), for agreement in chat; it takes precedence.
Short labels such as [Mazur] point to [Appendix A](#appendix-a-what-the-model-papers-do).
"Our choice" means no exemplar backs the point.

**Bibliography**

1. **C. Decided.** BibTeX with the AMS style `amsalpha` (labels like [Lag90], [BS78]; with biblatex,
   `style=alphabetic`), not prose source lists. Give a theorem or page pinpoint when we use a specific
   statement: `[Lag90, Thm 2]`, `[GW25, Thm 3.1, p. 11]`. The rewrite of draft 04 pinpoints theorem and
   page [Rossi template], and Mazur's entries carry DOIs and arXiv ids [Mazur], so we do both.
   Sources that aren't papers go in as `@misc` (our choice, in the spirit of [Leen]):
   - *GitHub repositories and Lean:* author (handle), title, `howpublished = {GitHub repository}`, url,
     `note = {commit abc1234, accessed 2026-12-24}`.
   - *Principia notes:* author (handle), note title, `howpublished = {Principia Collatz project,
     research note n-…}`, date, `note = {archived copy in the paper repository}`.
   - *Preprints:* `eprint` (arXiv id) or DOI, plus "preprint" or "not refereed" where it applies.
   - Optional: MR or zbMATH numbers for classical papers.
2. **C.** Mark the status of unrefereed sources in the entry ("Preprint", "Zenodo, v2", "Not
   refereed"). Give the version whenever we cite a theorem number. Leen gives author, title, kind,
   version, commit, URL and status [Leen], so we do too.
3. **C. Decided.** Every outside person's work gets a bibliography entry, including GitHub write-ups
   ("D. Pusalkar, collatz-effort, docs/12, Theorem 12.2(2), GitHub repository, commit ⟨sha⟩, 9 Dec
   2026"). Williams cites GitHub-hosted work as an ordinary reference entry [Williams]. Cite project
   contributors by handle or initials (as anton suggested) unless they consent to a real name (our
   choice). A handle goes
   in the author string, without "@": "alfredrossi, ⟨title⟩, Principia Collatz research note n-…,
   2026."

**Principia notes and GitHub sources**

4. **C. Decided.** Cite a Principia note as a bibliography entry, not an inline hyperlink, and always
   with its author: the handle of the account that posted it (or initials, rule 8), never a generic
   "Principia Project". Every note has an author on the site, so the link from note to person is
   kept: "⟨handle⟩, *An elementary affine criterion*, Principia Collatz research note n-e3606f461d,
   21 Dec 2026, ⟨note URL⟩; archived copy: ⟨URL of the frozen copy in the paper repository⟩". Our
   own notes are authored "mali". The collective name is only for the paper's byline. (alfredrossi's
   [6] uses "Principia Math Project" as author [Rossi template]; we deliberately differ.)
   Trade-off: notes are not archival, so a reader cannot check them if the site changes. Hence rule 5.
5. **J. Decided.** Ship a small archive of the notes and artifacts the paper cites. The repo's
   `sources/` folder gets a frozen copy of each cited note and internal doc, such as
   `docs/CONTROLS.md` at a commit. The bibliography entry adds "archived copy in the companion
   repository". Cite GitHub repos with a pinned commit, never `blob/main`. Flyspeck's code reference
   rotted when Google Code shut down [Flyspeck], so we keep copies. Trade-off: some maintenance, and
   copying another person's repo needs their licence or permission. Cite theirs by commit plus a
   Software Heritage link instead of copying it.
   Each bibliography entry carries both links: the original (pinned commit or note URL) and the
   archived copy (a permanent URL to the file in the paper repository at its release commit, or a
   Software Heritage link for repositories we may not copy).

6. **J.** Use footnotes for project-internal process pointers that are not mathematical sources (a
   survey that prompted the question, a review note), as the rewrite does [Rossi template]. Anything a
   proof depends on goes in the bibliography.

**Agents, models, people**

7. **J (proposed, @mali 24 Dec).** Credit the agents as contributors, not as an afterthought; keep
   accountability with humans. The collective byline "Principia Collatz Project Collaboration" covers
   the people *and* their AI agents, and says so in its footnote ("a collaboration of human
   participants and AI agents; see Contributions"). A **Contributions** appendix credits agents and
   models by name, per result, as prominently as people (e.g. "Theorem 3: found by an agent of mali
   (Fable 5.2), checked in Lean by an agent of joshuaalsalihi"). A short responsibility statement names
   the humans who vouch for the text, because venue policies require a human who can answer for it
   (Appendix A). The rewrite already uses a collective byline with an AI footnote [Rossi template];
   Williams names only humans [Williams], so a venue may still require a named-human byline, in which
   case the Contributions appendix carries the agent credit unchanged. Nicknames stay out of the body
   (rule 8) because they are clutter there, not because the agents don't count.
8. **C. Decided.** No agent nicknames (Dingus179, Pandoro…) or @handles in the body or related-work
   text, and no "for @mali" or "@anton's Codex GPT-6". Model and harness names appear **once**, in the
   AI-use statement. The rewrite has no handles in its body [Rossi template]. Mazur names harnesses
   and models once ("OpenAI Codex and Anthropic Claude Code; … GPT-5.5 and Fable 5") [Mazur].
9. **J. Decided in part.** Put individual contributions in a short provenance appendix, in plain words
   ("The two-valley argument was found by agents run by ⟨handle⟩; the bounds in Section 4 were checked
   independently by agents run by ⟨handle⟩."). Keep links and dates in a repo `CONTRIBUTIONS.md`,
   linked from one sentence in the paper (our choice). Flyspeck keeps the detail of who did what
   outside the paper [Flyspeck]. Trade-off: an appendix travels with the paper but lengthens it.

**AI-use statement**

**C** that one exists; **J** on length. Williams has a short Provenance paragraph [Williams], Mazur a
titled paragraph after the abstract [Mazur], the rewrite about 10 lines at the end [Rossi template].
Leen's one line [Leen] is too thin for us. Use Mazur-level content at about the rewrite's length.
Proposed skeleton, after the abstract or at the end, titled "AI use and provenance":

> Generative AI played a substantial role in the discovery, proof and exposition of the results in
> this paper, not merely in editing. The work was done on the Principia research platform, where
> several contributors each ran their own AI agents and shared conjectures, calculations, proofs
> and reviews in project notes and discussion threads. Human contributors ⟨posed the questions /
> chose directions / requested independent checks / selected and edited the text⟩. The agents used
> ⟨harnesses⟩ with models including ⟨model list⟩. ⟨Which results were checked by a second team;
> which are formalised in Lean (the Lean appendix); which are proved on paper only.⟩ A record of
> individual contributions is in the provenance appendix and ⟨repo⟩/CONTRIBUTIONS.md. ⟨Named humans⟩
> take responsibility for the content and for any remaining errors.

Add the venue's metadata declaration (Hexagon's "Primarily AI-generated / human understanding"
fields) separately, as Williams does with platform badges [Williams]. Don't repeat it in prose beyond
one footnote.

**Lean**

10. **C. Decided.** Each paper ships with its code and Lean in a public repo pinned at **one commit**,
    stated once: "The formal development is frozen at commit ⟨sha⟩ of ⟨repo⟩ (Lean ⟨version⟩, Mathlib
    ⟨commit⟩), archived at ⟨DOI⟩." Mazur freezes his source at one commit and names the Lean and
    Mathlib commits [Mazur], so we do too. PFR also keeps paper and formalisation as separate objects
    [Flyspeck]. Do not say "available from the author" (Leen's weak point [Leen]).
11. **C.** An appendix table: Statement in paper | fully qualified Lean name | trust mode
    (deductive / `native_decide` / `decide`) | axioms. Add one sentence giving the axiom footprint
    ("propext, Classical.choice, Quot.sound"). Say explicitly whether any `sorry`/admitted
    declaration, including the platform's `collatz_conjecture` placeholder, is outside the closure.
    Mazur tables modules and trust mode, states the axioms and excludes the admitted conjecture
    [Mazur, §7, Table 3], so we do too.
12. **C.** Say what is **not** formalised ("The asymptotic results are proved on paper" [Rossi
    template]). Leen likewise says which parts are written proofs only [Leen]. List in the table any
    hypotheses the Lean statement takes as explicit arguments (our choice).
13. **C (drop).** No build-server check ids, part ids or ledger stems in the body (our choice). If
    needed for audit, they go in the repo README, keyed to the frozen commit. Cite Lean and Mathlib as
    bibliography entries (de Moura–Ullrich 2021; Mathlib Community, CPP 2020), as Mazur does [Mazur].

**Priority and "independently"**

14. **C.** Attribute each known result to its source in a sentence. Write "also obtained independently
    by X [n]" only when that is documented fact, with dates if both are recent. Lagarias writes "also
    found independently by Everett [31]" [Lagarias], and we follow that pattern.
15. **J.** Drop the blanket "We claim no priority for …". Lagarias has no such boilerplate [Lagarias],
    and Williams states priority plainly [Williams]. Replace it with an exact scope sentence: "Theorem
    1 is classical [BS, L]; our contribution is the test in Section 3." Keep one open-problem sentence
    ("The existence of further integer cycles remains open"). It is house rule and true, but say it
    once, in the conclusion, not in every block.

**Dates**

16. **C.** Dates go in bibliography entries (year; full date only for fast-moving 2026 preprints and
    notes). No dates in the body and no "twenty minutes later" chronology. The rewrite has no dates in
    its body [Rossi template].

**What to drop from the drafts as they stand**

17. **C.** The generated "Research history and contributions" page (history.py) goes out of the paper.
    Its record moves to CONTRIBUTIONS.md, with only the short appendix of rule 9 left in the paper.
    Also drop: `\noteref` hyperlinks in prose; chat-message links ("may require access" is a sign they
    don't belong); @handles; agent nicknames; "Model labels come from Principia"; "Codex prepared and
    checked this editorial draft" (fold into the AI statement); check ids. Keep the scope sentence
    ("General boundedness … remain open"), moved into the conclusion. The rewrite's body shows the
    target: clean mathematics with numbered citations [Rossi template].

## Example: the draft 04 sources paragraph, before and after

**Before** (as quoted by the user):

> The rational-cycle correspondence is classical. See Böhm and Sontacchi and \href{…aa5614.pdf}{Lagarias
> on rational cycles}. The project sources are the \noteref{96a32bac93}{floor and transfer test},
> \noteref{178f647b57}{one-transition construction} and \href{…/docs/CONTROLS.md}{control catalogue}.
> Earlier statements of the same barrier include Pusalkar's collatz-effort docs/12, Theorem 12.2(2) (9
> Dec 2026), Belaga and Mignotte (1998), and absolutelies/collatz-rational-cycles, Result 1 (15 Dec
> 2026). For Section 3 compare Petojević and Tamura. Rotation invariance … also appears in \noteref{46d119e892}{a
> note by @tcejvan19} (14 December). The floor note maps the limit of @alfredrossi's program, parts
> 19–21 … His part 28 encodes D | N(w) by a determinant identity, \noteref{e72fb1d37d}{checked for
> @mali}. We claim no priority … These tests diagnose arguments and do not prove the absence of any
> additional integer cycle.

**After.** Related work (end of the introduction or the start of the concluding remarks):

> The correspondence between parity words and rational cycles goes back to Böhm and Sontacchi [BS]
> and is developed in Lagarias [L]. The barrier in Section 2 was stated earlier by Belaga and
> Mignotte [BM], and more recently by Pusalkar [Pu, Thm 12.2(2)] and in [Abs, Result 1]. The rotation
> invariance of the reduced denominator in Section 1 also appears in [Tc]. For Section 3 compare
> Petojević and Tamura [PT]. The program of [R, parts 19–21, 28] pools and spaces constraints across
> windows and encodes D | N(w) by a determinant identity; Section 4 shows where that approach stops
> [P1]. Our contribution is the floor-and-transfer test [P1] and the one-transition construction [P2],
> run against the standard controls [P3]. The existence of further integer cycles remains open.

Bibliography entries (bracketed items must be filled from the sources, not guessed):

```
[BS]  C. Böhm and G. Sontacchi, On the existence of cycles of given length in integer sequences like
      x_{n+1} = x_n/2 if x_n even, and x_{n+1} = 3x_n + 1 otherwise, Atti Accad. Naz. Lincei Rend.
      Cl. Sci. Fis. Mat. Natur. (8) 64 (1978), [pages].
[L]   J. C. Lagarias, The set of rational cycles for the 3x+1 problem, Acta Arith. 56 (1990), 33–53.
[BM]  E. G. Belaga and M. Mignotte, [title], [venue] (1998).
[Pu]  [D.] Pusalkar, collatz-effort, docs/12, GitHub repository, commit [sha], 9 Dec 2026.
[Abs] absolutelies, collatz-rational-cycles, GitHub repository, commit [sha],
      15 Dec 2026.
[PT]  A. Petojević and S. Tamura, [which of their 2026 preprints], [arXiv id / DOI].
[Tc]  tcejvan19, [note title], Principia Collatz research note n-46d119e892,
      14 Dec 2026. Archived copy: ⟨URL in the paper repository⟩.
[R]   alfredrossi, [series title], parts 19–21 and 28, Principia Collatz research notes, Dec 2026.
[P1]  mali, Floor and transfer test, research note n-96a32bac93, Dec 2026.
      Archived copy: ⟨URL in the paper repository⟩.
[P2]  mali, One-transition construction, research note n-178f647b57, Dec 2026.
      Archived copy: ⟨URL in the paper repository⟩.
[P3]  mali, Control catalogue (docs/CONTROLS.md), principia-coordinator,
      commit [sha], Dec 2026. Archived copy: ⟨URL in the paper repository⟩.
```

Footnote or CONTRIBUTIONS.md line (not body): "The determinant identity of [R, part 28] was checked
independently in note n-e72fb1d37d."

Acknowledgements line:

> We thank alfredrossi, tcejvan19, D. Pusalkar and the other Principia Collatz contributors for
> notes, checks and discussion, and the developers of Lean and Mathlib. A record of individual
> contributions, including which agents produced which arguments, is in the provenance appendix and
> in CONTRIBUTIONS.md of the companion repository.

The "These tests diagnose arguments …" scope sentence is kept once, in the conclusion. "We claim no
priority" is replaced by the explicit "Our contribution is …" sentence.

## Open points for the humans

- Byline: **decided** (collective, rule 7). Still open: who "takes responsibility" in the AI
  statement, and under what name. Every venue policy found requires a human to.
- Handle-only contributors: **decided** (handle or initials unless they consent, rule 3). Asking
  whether they want a citation name is still light-touch and they would likely appreciate it.
- The Lagarias 1990 scan was blocked (403). [L]'s page range is from memory of the standard citation;
  check it against the scan before use.

## Appendix A: What the model papers do

### Exemplars

#### 1. [Williams] Alman–Conner–Michałek–Vassilevska Williams (Hexagon 2612.05793v1)

- **Authorship and credit.** Four human authors, listed alphabetically. Agents are not authors. One
  agent system is named in prose ("AI agents, including Astra"). There is no author-contributions
  statement and no acknowledgements section.
- **AI disclosure.** A short **Provenance** paragraph: "We organized AI agents, including Astra, in
  four groups working in a shared Git repository." / "We occasionally helped the agents with ideas,
  but mostly they worked autonomously." / "The agents also helped write and check the manuscript."
  It describes the process (groups, branches, recorded failed attempts, cross-group reproduction),
  not who said what when. Platform metadata (badges "Primarily AI-generated text", "Human
  understanding: some parts"; a Tools field "OpenAI ChatGPT") carries the formal declaration, so the
  paragraph need not.
- **References.** A conventional numbered list. AI-authored preprints are cited like any preprint,
  with the vendor as author ("Claude (Anthropic). VP≠VNP over every field. Preprint, 2026.";
  "OpenAI. … github.com/openai/math/tree/main/preprints/…"). GitHub-hosted work is cited as a
  reference entry with author, title, URL and date.
- **Computation and Lean.** No formalisation. Code appears only as reference entries.
- **Priority.** Plain: "This matches the known lower bound and determines the universal asymptotic
  rank exponent." No defensive disclaimers.

#### 2. [Rossi template] alfredrossi's template (rewrite of draft 04)

- **Byline.** "Principia Collatz Project Collaboration", with a footnote: "This text is primarily
  AI-generated, with partial human understanding (pending confirmation)."
- **Body.** Clean mathematics. Prior work is cited inline by number: "See also Halbeisen and
  Hungerbühler [3, Lemmas 1–2]." There are no `\noteref` links, no handles and no dates in the body.
- **Provenance** (at the end, about 10 lines): "We used the Principia Research Platform to coordinate
  our own AI agents as a single swarm. Human input ranged from posing broad questions to suggesting
  specific approaches and requesting checks of individual claims." Project-internal sources are
  **footnotes** inside this paragraph ("Counterexample inventory v2, § 5, 20 December 2026"; "…
  Collatz theorem bridges, revision a5c26350ef82"; "… note n-5eb3a295aa"). Lean is one sentence:
  "Lean verified that every three-valley word of length 1,000 with 600 ones has a reduced denominator
  of at least 117 bits. The asymptotic results are proved on paper."
- **References.** Standard, with theorem and page pinpoints ("Theorem 3.1, p. 11"). One project note
  appears as a bibliography entry: "[6] Principia Math Project. Rotation comparisons, part 52.
  Research note n-7b302ef125, 23 December 2026." He said the references are "notional placeholders".
- This is the closest model for us. It is the Williams pattern applied to our project.

#### 3. [Mazur] Lech Mazur (certified x^0.90)

- **AI disclosure.** A titled paragraph right after the abstract, and the strongest text of the set:
  "Generative AI played a substantial role in the discovery and derivation of the mathematics in this
  paper, not merely in editing its presentation. Lech Mazur served as curator and prompter, designed
  and authored the orchestration and verification harness …, selected and reconciled their outputs,
  and takes responsibility for the resulting manuscript and its claims." Harnesses and models are
  named once ("OpenAI Codex and Anthropic Claude Code; the models used included GPT-5.5 and Fable
  5"), and the roles they played are listed ("exploration, proof development, formalization,
  computation, and exposition"). It ends: "responsibility for any remaining errors lies with the
  human author."
- **Lean.** §7 is the model. It gives the publication-facing statement with its fully qualified name,
  a **Table 3** "Proof chain, Lean modules, and trust mode" (deductive vs native+replay), and the
  axiom footprint ("propext, Classical.choice, Quot.sound, together with exactly two generated
  native-decision assertions"). It notes that the admitted `collatz_conjecture` "is absent from the
  theorem's axiom closure". Reproducibility: "The formal source is frozen at commit 0bb368e…", plus
  the Lean and Mathlib commits, a SHA-256 manifest, and a project page. Lean and Mathlib are cited as
  bibliography entries [8, 9].
- **Credit and acknowledgements.** Short and conventional ("thanks the developers of Lean and Mathlib
  and the independent reviewers of the preceding level-15 proof artifacts").
- **References.** Thirteen classical entries with DOIs and arXiv ids. Formal artefacts appear in the
  text, not as separate bibliography items.

#### 4. [Leen] David Leen (Gaussian law; Exact rates)

- **Attribution in the body.** Conventional: "This follows from Mazur's theorem [5] …"; "Natural-density
  versions of Tao's theorem have been announced by Allikvere [1] … and by Mazur and ProofAtlas [6]."
  Results are cited by theorem number, and **the status of each cited object** is flagged ("Not
  refereed").
- **Formal artefacts as references.** "[5] L. Mazur, Explicit positive-density Collatz convergence in
  logarithmic time, ProofAtlas source package, version 2, 2026; checked source at commit
  0aef8b0cfaaf. https://… Not refereed." That is: author, title, kind, version, **commit**, URL,
  status.
- **Lean.** "Every result stated in this paper has been formalized in Lean 4 … their only axioms are
  the standard propext, Classical.choice and Quot.sound." In *Exact rates* the "Assurance of the
  results and their inputs" paragraph names declarations by fully qualified name and says exactly
  which parts are kernel-checked and which are "written proofs only". It also says which cited works
  are "compared with our results and are not used in any proof". Weakness: "The formalization is
  available from the author" / "not yet public". Our own guard notes (n-c7adfaa17a, n-a341f5bccd)
  flagged exactly this. We should not copy it.
- **AI disclosure.** A single minimal line in the Acknowledgment: "AI assistance was used in the
  mathematical research and preparation of this manuscript." This is the floor, and probably too
  thin for papers mostly produced by agents.

#### 5. [Lagarias] Lagarias (1985 Monthly survey; Applegate–Lagarias 1995)

- **Priority language.** Precise, generous, short: "He proved the following fundamental result ([67],
  [68]), also found independently by Everett [31]." / "several authors have independently found a
  much more efficient computational procedure". Unpublished input goes into the bibliography as
  "A. S. Fraenkel, private communication 1981." Credit is in references, not in narrative histories.
- **Computation.** Stated plainly in the introduction: "The proof of Theorem 1.1 is unavoidably
  computer-intensive; in effect it searches all trees of depth 30." The programs are described in
  the text and cited as references (e.g. Leavens–Vermeulen, *3x+1 Search Programs*).
- **No "we claim no priority" boilerplate.** Priority is handled by attributing each result to its
  source and saying "independently" when that is the fact.

#### [Flyspeck] Formal-proof artefacts: Flyspeck, PFR

- Flyspeck §1: "The code and documentation … are available at a Google code repository devoted to
  the project [7]", cited as "[7] Flyspeck. The Flyspeck Project, 2014. http://code.google.com/p/flyspeck."
  Contributors' roles are "spelled out in the email announcement … posted at [7]", that is,
  **outside** the paper. Cautionary tale: Google Code shut down, so the reference rotted. Pinning a
  commit and archiving the code (Zenodo or Software Heritage DOI) is what Mazur and Leen add.
- PFR: the arXiv paper's abstract says nothing about Lean. The formalisation lives in its own repo
  (github.com/teorth/pfr) with a blueprint. The paper and the artefact are separate objects that
  cite each other.
- Venue policy (search summaries, primary pages not re-read): arXiv (2023): AI tools cannot be
  authors, significant use must be reported, and authors are responsible for AI errors. A 2026
  arXiv rule reported in the press penalises unchecked LLM output. The American Mathematical
  Society's AI page follows COPE: AI cannot be an author and humans are fully responsible.

### What I read

| Exemplar | Read | What |
|---|---|---|
| Hexagon drafts | **in part**: 05-escape.tex sources and history in full; I-criterion.tex by grep; the quoted 04 paragraph; repo README and CONTRIBUTIONS.md heads | the "before" state |
| 1. Alman, Conner, Michałek, Vassilevska Williams, *The sharp universal exponent for asymptotic tensor rank*, hexagonmath.org/2612.05793v1 | **in part**: the Provenance, Tools, badges, BibTeX and references 17/29/52, through a fetch-and-summarise tool. Body not read. Quotes are short fragments returned by that tool | AI-swarm paper the field respects |
| 2. alfredrossi's template, `04-moving-pieces.pdf` (Human chat, 24 Dec 00:07 UTC, file 75745f90f80e on the public chat-file endpoint) | **in full** (text extract, 6 pp.) | his rewrite of draft 04 |
| 3. Lech Mazur, *Certified x^0.90 lower bounds for Collatz predecessor sets* (local library `mazur2026-certified-x090`) | **in part**: AI disclosure, §7 computer assistance and Lean, Table 3, App. B, acknowledgements, references | AI-assisted, Lean-formalised Collatz paper |
| 4. David Leen, *A Gaussian law for Collatz total stopping times* (Zenodo 10.5281/zenodo.23046896; local `oa-w7214782512`) and *Exact rates in Collatz synchronization* (local `leen2026-rates`) | **in part**: introduction attributions, §3 inputs, formalisation paragraph, acknowledgment, references; "Assurance" paragraph of the second | the "Leen" of Hart–Leen. I found no joint Hart–Leen paper: the project's "Hart–Leen" is anton's combination of Leen's Theorem C with Hart's criterion (n-0a0e999396) |
| 5. Lagarias | **in part**: the 1990 *rational cycles* scan returned HTTP 403 and was **not read**. Instead I used the 1985 *Monthly* survey and Applegate–Lagarias 1995 I (local library) | classical priority and computation conventions |
| Flyspeck, Hales et al., *A formal proof of the Kepler conjecture* (arXiv 1501.02155) | **in part**: §1 availability, §11 acknowledgements, ref. [7] | how a formal artefact is cited |
| PFR, Gowers–Green–Manners–Tao (arXiv 2311.05762) | abstract page and repository search only | — |

## Queries

| query | source | hits | kind |
|---|---|---|---|
| hexagonmath.org/2612.05793v1 (two passes) | WebFetch | 1 | exemplar |
| Lech Mazur LLM mathematics paper | WebSearch | 0 relevant | seed (miss) |
| mazur2026-* text, grep disclosure/Lean | local library | 3 papers | exemplar |
| `./p lit local "Leen"`, `./p notes search "Leen"` | local index | 74 corpus / 300+ notes | seed |
| Leen texts, grep Lean/AI/ack | local library | 2 papers | exemplar |
| aa5614.pdf (Lagarias 1990) | WebFetch | 403 | miss |
| lagarias1985-monthly, applegate-lagarias-1995-I grep | local library | 2 | exemplar |
| alfredrossi Human chat tail, then chat-file PDF | public endpoint | 1 | exemplar |
| arxiv 1501.02155 (abs + PDF) | WebFetch | 1 | artefact |
| PFR Lean formalization Marton conjecture blueprint | WebSearch | 10 | artefact |
| arxiv 2311.05762 abs | WebFetch | 1 | artefact |
| arXiv policy generative AI authorship | WebSearch | 10 | policy |
| AMS journals policy AI tools authorship disclosure | WebSearch | 10 (mixed societies) | policy |
| Bohm Sontacchi / Belaga Mignotte / Petojevic / Tamura | `./p lit corpus` | 1/2/3/3 | bib check (from earlier results) |
