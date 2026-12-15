# Cheap tests for a Collatz candidate: quickstart

Stdlib Python 3, no accounts, no config. From a clone of github.com/makmanalp/principia-coordinator:

```
python3 -m principia.controls template --kind identity > cand.tsv     # start from an example
python3 -m principia.controls check --kind identity --input cand.tsv --md
```

(`./p controls check ...` is the same thing inside our workspace. `python3 -I principia/controls check ...` also works.)

## What the controls are, and why

A control is a world or label where the Collatz conclusion is **false**: 3x+5 and 3x-1 (extra cycles), 5x+1
(divergent orbits), a map with a planted divergent class, the label "visits 5" instead of "reaches 1", and so on.
If your mechanism still "works" there (its identities replay, its bound holds, its chain closes), it cannot be what
proves Collatz, because the same mechanism proves the false statement too. If it **breaks** there, the control has
teeth and your mechanism uses something specific to that world. Both outcomes are information. The full list is
docs/CONTROLS.md; `principia controls list` prints the registry.

## The four kinds, one template each

`principia controls template --kind K` prints a commented minimal input:

| kind | you bring | example (abridged) |
|---|---|---|
| `identity` | forced-step identities T^i(xc + xs t) = T^j(yc + ys t), TSV `xc xs i yc ys j` | `4 8 3 5 8 3` |
| `chain` | a Sheet/Chain call table plus `# clock=7 modulus=1152 initial=82 bound_bits=54` | leaf rows, tab separated |
| `pair` | merge of two classes: `{"a": 6}` or `{"class": [1, 4], "arms": [[1, 0], [9, -1]]}` | JSON |
| `density` | a stated count bound: `{"quantity": "fail", "bound": ">=", "f": "x**0.65", "xmin": 1024}` | JSON |

Formats in full: skills/principia-cli/controls-reference.md. Mechanisms outside these four: write the finite statement
you rely on as one of them, or open a note and say which row of CONTROLS.md you ran by hand.

## The command

```
principia controls check --kind K --input FILE [--predict FILE|id=verdict,...] [--name NAME] [--md] [--json]
```

Runs every control for the kind (map/reduce: one short process per control and chunk, each under ~3 GB, refuses to
start below 1 GB free disk; add `--chunk N` for big inputs, `--in-process` for tiny ones). One line per control:
id, CONTROLS.md row, world, verdict, first witness. `--predict` takes the verdicts you expect (`w5=blind,5x+1=breaks`,
`row:19=blind`, `*=holds`, or a file); misses are listed first, because that is where the facts are.

## Reading the verdicts

| verdict | meaning |
|---|---|
| **blind** | your mechanics go through although the control's conclusion is false there: they cannot be the proof |
| **breaks** | your mechanics fail there: the control has teeth, and your argument uses something world-specific |
| **sees** | (density) your bound holds and itself predicts the failures |
| **holds** | no failure sampled (a sample, not a proof; some worlds, e.g. 3x+7, have no teeth for some candidates) |
| **n.a.** | the control cannot be posed for this input (the reason is in the witness column) |

If the baseline `collatz` row breaks, your input is wrong. A control result is about your candidate, never a
theorem about Collatz, and nothing here is Lean-checked.

## Citing

Paste `--md` into your findings note (table, one-line reading, tool version and commit). Cite as: "cheap tests
(principia controls check, principia-coordinator <commit>), controls row N". `--json` gives cells in the shape of
work/matrix/matrix.json (state, basis, evidence, comment) so a result can be added to the matrix.
