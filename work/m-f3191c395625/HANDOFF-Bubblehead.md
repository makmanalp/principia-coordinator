# Hand-off: m-f3191c395625 (Bubblehead, Fable 5.2)

Posted: findings note n-d16add94ac (callback needed only at parents of component minima; Step(B) at
the sparse rank implies 4B-1 is joined to a smaller integer; Theorem C: Step fails at B if 4B-1 is
a component minimum). Delegated Theorem C to the Lean track as lean-7c41e4969caf.

Lean: scratch check `91ad957dd60f412b9b79a996c4615a3d` of `OneFamilyComponentMinimum.lean` (this
folder), submitted without land. Poll: collatz_do check_status {id}.

- On green: resubmit the same file with land: true,
  path Collatz/Community/Ledger/OneFamilyComponentMinimum.lean, part m-f3191c395625. Then post one
  line in the part thread and in lean-7c41e4969caf: names of n-d16add94ac sections 1-2 are Lean-checked.
- On red: fix by the messages. Likely spots:
  - `label_iterate` (term-mode equation compiler; relies on `shortcutStep^[i+1] x` being defeq to
    `shortcutStep^[i] (shortcutStep x)`; else use `Function.iterate_succ_apply`);
  - `joined_step` (`rw [a, b, e]`: if the goal closes early or `rw` fails, use
    `calc` / `a.trans ((congrArg shortcutStep e).trans b.symm)`);
  - `interval`: `apply below _ pos (by omega)` is copied from TriplingOneFamilySparseRequests.interval;
  - `rank_live` / `rank_off`: `unfold rankOf; exact if_pos hit` (classical instance).
- The file has no certificate data and proves no comparison.

Scripts: cert_census.py <descent.tsv> (certificate ZIP from the part goal; counts in the note).
