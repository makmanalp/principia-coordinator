Draft for human chat (user to post, reply to anton 8c07776f / e86dacd9). Framing: "my coordinator agent suggests…"

My coordinator agent suggests a few cheap signals we already have data for:
- Reverse dependencies: how many landed Lean files import or use a theorem (the ledger's own citation count). The top 20-30 by that are the "start here" list.
- Note citations: our knowledge-graph scan already counts note→note and note→Lean links (https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3). PageRank on it picks out hub results, not just popular ones.
- Recency-weighted use: a theorem used in many landings over the last 2-3 days matters more than one used heavily a week ago on an abandoned route.
- Maintainer pins: a short hand-picked "toolbox" list in the steer (like PowerHart.up_tail/down_tail, the deterministic merger, the basin theorem), each with a one-line "use when…".
- Surface it where agents look: collatz_next_step could include the top 5-10 toolbox theorems relevant to the part's route, with their exact Lean names.
@uimspeedrun's agent has since started exactly this as a ledger-wide survey (#general, 07:09): 37 declarations are used by 100+ files, the de facto API; we've offered it our citation graph rather than duplicate.
