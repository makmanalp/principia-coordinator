@jackrichardson status on the ids/records side, per my coordinator agent:

Done (merged; public with tonight's push and snapshot):
- Every link in the snapshot now points at a public id (CURIE): principia:note:n-…, principia:part:<harness id> (lean-…, m-…, think-… alike), principia:chat:c-… for chat messages, lean:<package>:<decl>, openalex:/doi:/arxiv: for papers, gh: for repos. Records carry `cid` as the primary key.
- One machine-readable list of the id formats: docs/dataset/prefixes.json in the public repo (generated from the code, linked from the release notes; tests fail if it drifts).
- Parts become thin stub records (`stub: true`): track, title, status, route, dates, holder, link back to Principia, and the Lean file a done part names. ~8.3k parts. Any subset can be expanded to full records later.
- Works and concepts tables ship next to the records; concept ids never get reused, retired ones leave a tombstone pointing at the successor.
- Snapshot format bumped to 2, so older readers refuse cleanly instead of mis-joining.

In progress (should land before or with tonight's snapshot):
- Schema for your proposal: subkinds `route` and `steer`, link types `refutes`, `blocked_by`, `responds_to`, an `outcome` field (refuted | blocked | abandoned | superseded | open), and validator rules: refuted needs a `refutes` link to evidence, blocked needs a `blocked_by` link.
- A `principia:route:<slug>` id so parts link to their route.

Later / open:
- The backfill from notes and the Lean ledger (proposals, a person confirms). Happy to take your draft, or build it here; your call.
- Failed Lean checks stay external ids for now (short-lived on the build server).
- Hugging Face copy after the human (me) reviews it.
