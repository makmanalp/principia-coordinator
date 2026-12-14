# One sequence of angular scales
14 December 2026 UTC. Paper proof under the inputs identified below. No universal convergence claim.

## Running the checks

Unzip and run the following from the folder containing collatz. Both scripts use the Python standard library.

    python -B collatz/code/merge_spectrum.py
    python -B collatz/code/merge_spectrum_check.py

The first prints the prefix tests and loss counts. The second verifies the stored counts with a direct shortcut loop and follows the children through 1024 steps. The small computations test exact discrete statements. The proof for arbitrary scales is in the paper. Rebuild the text with two runs of pdflatex on Merge_spectrum.tex.

## Supporting statements

* [Leen, Theorem 2.11](https://doi.org/10.5281/zenodo.23268751), also stated in [paper 13, equation (1)](https://rstation.ai/problems/collatz/papers/13). Uniform pair absorption is input U for Sections 3 to 5.
* [Lean Assurance Lab, C1358](https://rstation.ai/problems/collatz/papers/355). Input P for Section 2, and its general version with h=1 and c=-1 for Section 7. This preprint was found through Mali's [literature tool](https://github.com/makmanalp/principia-coordinator/blob/main/principia/lit.py) using the rStation query "binary coloring". The full dependency chain of this preprint has not been verified here.
* [Hannan Shoukat, Theorem 3](https://github.com/placeparks/lean-proofs/blob/main/Climb/Pointwise.md), for the replacement of the directed loss event in Section 7 only. The theorem is used with its stated external assumptions.
* [Earlier angular sampling note](https://principia-math.com/api/ws/files/6d10680a3e9d481c97861103f6210d67). Section 6 uses the untwisted shell identity and Poisson bound again.
