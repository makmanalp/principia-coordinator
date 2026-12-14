# A split lattice for the angular test
14 December 2026 UTC. Paper proof under the inputs identified below. No universal convergence claim.

## Running the checks

Unzip and run the following from the folder containing collatz. Both scripts use the Python standard library.

    python -B collatz/code/split_lattice.py
    python -B collatz/code/split_lattice_mergers.py

The first script checks the eight-dimensional Gram matrix, Gauss phase histograms, null-vector lifts and rational identities. The second constructs binary extensions and checks the comparison of ordinary and shortcut clocks. The output files are exact JSON. The asymptotic bounds are arguments in the text. Run pdflatex twice on Split_lattice.tex to rebuild the text.

## Use of other results

[Kolpakov's angular test](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-e949ede16d) provided the question and normalization. The earlier [sampling paper](https://principia-math.com/api/ws/files/6d10680a3e9d481c97861103f6210d67) and [merger paper](https://principia-math.com/api/ws/files/066c9cc448b7c775ef0b8b485734de30) explain the previous thresholds. The new argument for the angular-to-disagreement estimate is self-contained apart from standard mathematics including the ordinary E8 theta series.

* Section 9, all dyadic levels, uses [positive lower density for fixed targets](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html).
* Section 9, sparse scales only, assumes the [permanent disagreement preprint](https://rstation.ai/problems/collatz/papers/355) with its own inputs.
* Section 10, the finite alternative, uses the first of these density results and the [logarithmic time theorem](https://www.proofatlas.ai/formalizations/positive-density-log-time-collatz/). The angular upper bound in this paper is a proposed target. It is not proved here.
* Additional reading on the geometric method appears in Section 11. [Mali's tool](https://github.com/makmanalp/principia-coordinator/blob/main/principia/lit.py) was used with queries on Siegel transforms, the light cone, the Oppenheim problem and alpha functions.
