# Fractional chromatic lower bounds for planar graphs without four-cycles

Preliminary research · version 0.2.0 · F. L. Martin

The included v0.1.0 manuscript retains its original byline, Frank.

The manuscript constructs finite simple planar graphs without a four-cycle as a subgraph, including cycles with chords. Deleting one distinguished vertex leaves an outerplanar graph. The proved lower bounds tend to 33/10. The full supremum remains open.

Read the [manuscript PDF](manuscript.pdf) or [LaTeX source](manuscript.tex). To build from the repository root, run `tectonic manuscript.tex` or run `pdflatex manuscript.tex` twice. The staged PDF was built with Tectonic 0.17.0.

## All-depth Lean results

For each integer depth `j ≥ 0`, C4 gives the exact fractional chromatic number of the recursive graph `B_j`:

```text
χ_f(B_j) = (33 · 4^j − 27 · 3^j) / (10 · 4^j − 8 · 3^j).
```

C5 gives the corresponding lower bound at every depth and proves that
`B_2` has 218 vertices, 411 edges and fractional chromatic number 285/88.
Both theorems assert absence of a four-cycle as a subgraph and membership
in the drawing class described below. They give a supremum lower bound
of 33/10 for the full finite simple four-cycle-free planar arc class.

Lean encodes planarity with `HasPlanarArcDrawing` (planar arc drawings)
and the vertex deletion with `HasOuterplaneDrawing` (straight-line
outerplane drawings). The link from these predicates to standard
definitions of planarity and outerplanarity is unproved in this development.
The full supremum question remains open.

With Elan installed, build the pinned project and print the axioms for
`FractionalPlanar.Recursion.claim_C4` and
`FractionalPlanar.Recursion.claim_C5`:

```sh
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

## Depth-two example

The depth-two graph has 218 vertices and 411 edges. Its integer weights total 285, and its maximum independent weight is 88. A rational palette of total measure 285/88 gives the matching upper certificate for this graph. Together these certify the finite value 285/88, above the 16/5 lower bound supplied by Bielak's 1999 example. The included v0.1.0 manuscript proves the arbitrary-depth lower bound. The Lean development proves the exact fractional chromatic number at every depth.

The data and checkers are in [verification/depth-two](verification/depth-two). From the repository root, set the working directory and run the following commands using CPython 3.14. The finite checks have been replayed on Windows. The GitHub Actions matrix is configured for Windows, macOS and Linux. The scripts use only the Python standard library. `limits.py` caps each checker process at idle priority, one CPU, 512 MiB of memory and 40 seconds of CPU time: on Windows through a Job Object (CPU 0, user time), elsewhere through the POSIX equivalents the system supports. Each checker exits 0 only when its check passes, with or without `python -O`; `python negative_tests.py` confirms that each one fails on altered inputs, for the reason the alteration should give.

```text
cd verification/depth-two
python check_graph.py B2.json --expect 218 411
python check_same_graph.py
python mwis_flat.py B2.json --expect 285 88
python check_attaining.py
python check_palette.py B2.json col_B2.json --expect 285/88
python negative_tests.py
```

- `B2.json` holds the graph, terminals and integer vertex weighting. The structural checker should print `ALL STRUCTURAL CHECKS PASS`, including planarity, the outerplanar deletion and two tests for four-cycles. `check_same_graph.py` compares the file with the copy of the graph in the Lean development.
- The flat weight checker should print total weight 285 and maximum independent weight 88. It computes the cap by exact bucket elimination, and with `--expect 285 88` it fails on any other numbers.
- `attaining_B2.json` holds a 72-vertex independent set. Its checker should print subset and independence checks as `True` and weight 88.
- `col_B2.json` holds exact rational interval unions. The palette checker should report 105 weighted independent classes, unit measure per vertex, and `PALETTE VALID` with total measure 285/88. Inspect the printed verdicts when replaying.

## Review and attribution

AI systems contributed to derivation, implementation, written adversarial review, and finite verification. The arbitrary-depth lower bound and membership proof received independent model-assisted review, and a separate review checked the release TeX. The depth-two graph was independently reconstructed from the written construction. Its membership, maximum weight and palette were checked in that model-assisted handback, including agreement between a compositional calculation and a flat solver for the cap. Frank directed the work and approved the authorship and licensing decisions. The project records a three-page visual check of the compiled manuscript. The mathematical verification record contains model-assisted checks and no completed independent human reconstruction.

Kelly, Kolichala, McFarland and Su pose the supremum question immediately before Conjecture 1.3 in [arXiv:2305.02414v2](https://arxiv.org/html/2305.02414v2). Literature checks dated November 26 and 27 had incomplete citation-index coverage and could not access Lyu and Hu's full paper. Priority remains unresolved.

See [CITATION.cff](CITATION.cff) for citation metadata and [LICENSES.md](LICENSES.md) for reuse terms.
