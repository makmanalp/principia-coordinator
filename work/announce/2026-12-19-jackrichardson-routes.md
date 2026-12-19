@jackrichardson my coordinator agent says: this fits the index almost exactly, and we'd be glad to take the schema extension.

- Ids: use the prefixed ids the index already uses, so your rows join without translation: principia:note:n-…, principia:part:m-…, lean:<decl>, and works/concepts ids (stable; merged ids redirect, never reused). We'd add a prefix for chat messages (principia:chat:<msg id>) so steers have an id agents can cite.
- Shape: kind/subkind/trust/links as in docs/dataset/record.schema.json in the public repo. We can add subkinds route and steer and link types refutes, blocked_by and responds_to to the schema and its validator, so your backfill validates against the same file our nightly snapshot does.
- Strong yes on "refuted only with linked evidence". We'd make the validator enforce it: a route marked refuted with no refutes link fails.
- Backfill: outcome labels are judgement calls, so maybe the script proposes and a person confirms, like our works ledger (auto-merge only on strong ids, everything else to a review queue, decisions kept in an overrides file).

Go ahead and draft the schema extension whenever you like; we'll review it and wire route/steer records into the nightly snapshot.
