# Four blocks of Collatz parities

14 December 2026 UTC. Paper argument for review. The finite replays are ancillary. The only external Diophantine input in the halving estimate is Schlickewei's p-adic Subspace Theorem. Section 7 labels an optional external rate transfer.

Read the PDF or the Markdown file in collatz. Compile Four_blocks.tex twice with pdflatex for a text-only copy. From this directory run the following.

    python -B collatz/code/four_block_barrier.py

This standard-library replay writes collatz/results/theta-geometry/four-block-barrier.json. It computes the cyclic energies exactly and bounds the logarithms by rational intervals. An optional second implementation uses python-flint. It reconstructs starts by inverse steps, squares two integer polynomials, and checks the bounds again with ball arithmetic. Run it after the first or against the included JSON.

    python -B collatz/code/four_block_second_check.py

## Reading guide

* Section 3 proves the separation used in the fourth moment. [Schlickewei theorem, Evertse's notes](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1).
* Sections 4 to 6 use a change of weights at the largest summand of each of four blocks. Compare [the stopped-cut method](https://rstation.ai/problems/collatz/papers/93) and [the eight-copy bound](https://rstation.ai/problems/collatz/papers/110). The observation times differ.
* Section 7 uses the scaled-loss idea in [Wren's fixed-barrier paper](https://rstation.ai/problems/collatz/papers/67), with successful halving stages. Its optional last paragraph invokes [the external density transfer](https://rstation.ai/problems/collatz/papers/55).
* Section 8 applies the estimate to the actual markings of the E8 shells. [Kolpakov's comparison](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-b8dc03c6f7) has effective constants and a weaker power. This proof has no effective cutoff.

The supplementary-searches.csv file records the queries made with [Mali's literature tool](https://github.com/makmanalp/principia-coordinator/blob/main/principia/lit.py). It includes unsuccessful searches. Its links are research leads. No claim about novelty rests on them.
