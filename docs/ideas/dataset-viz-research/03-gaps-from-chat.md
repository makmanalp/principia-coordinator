Mostly, but not completely. The two reports cover the literature well. Several things that came up in the chat itself aren't in either one:

**Only in the chat, not in either report**
- **How the counts change the plan:** the table of thresholds (internal vs. dangling `refs`, note-link density, date span, number of cross-layer links, and so on). Neither report has it, and it's what decides which analyses are worth running.
- **The idea-by-idea review of your agent's list.** That includes the two availability mistakes: #8 (coauthor graph) and #17 (author career lines) are marked "have", but corpus records don't ship authors, so both need OpenAlex data. It also includes the fix for #15: monthly PageRank tracks your collection, not the field, so compute it by publication year instead.
- **The things the agent's list was missing:** main path, CD index, the topic-shift alluvial, note reuse rate, and status transitions. Report 1 explains these methods but doesn't compare them with the agent's list.
- **The rough answers to the agent's open questions:** which views mathematicians would use weekly vs. look at once, and interactive vs. static.

**Not covered anywhere yet**
- **The dataset's actual numbers.** Neither run could read the manifest, the schema or `RECORDS.md`, so edge counts by link type and date coverage are still unknown. You said that part will be done elsewhere.
- **The low-priority ideas:** #3 arrival stream, #11 languages, #19 where search fails, #20 duplicates, #21 licence map. None of them needed literature research.
- **Tooling and design choices** for a web page built over the SQLite file. That's a build decision rather than a research question.

**One correction to report 2.** It says it couldn't confirm the cycle bound of 68 in your agent's list. As I remember it, 68 was Simons and de Weger's original 2005 result (no m-cycles for m ≤ 68), later raised to 75. So 68 is probably right and just wasn't found in the run. Check it before charting, along with the other values the report flagged: x^0.3, the Sinai step, 0.8892 and 17.

Also treat the 2026 claims in both reports as provisional until someone checks them: the AI-produced Collatz bounds, the disruption-index critiques, and the Mathlib network paper. Many of them come from preprints, GitHub repos or aggregator sites.

To get everything in one place, I can merge both reports and the chat findings into a single doc: the dataset summary, the threshold table, the agent-list review with corrections, and a prioritized build list.

Want me to put all of that into one doc?
