# v0.2.0 preliminary release

F. L. Martin. The included v0.1.0 manuscript and its original byline,
Frank, are preserved.

The Lean development states and proves C4, the exact fractional chromatic
value of the recursive graph at every integer depth `j ≥ 0`:

```text
χ_f(B_j) = (33 · 4^j − 27 · 3^j) / (10 · 4^j − 8 · 3^j).
```

C5 gives the all-depth lower bound and certifies 218 vertices, 411 edges
and exact value 285/88 at depth two. Both give the lower bound 33/10 on
the supremum for finite simple four-cycle-free graphs in the planar arc
encoding. Lean uses `HasPlanarArcDrawing` for planar arc drawings and
`HasOuterplaneDrawing` for straight-line outerplane drawings of the
vertex deletion. The link to standard planarity and outerplanarity is
unproved in this development.

This release adds a pinned Lean project and GitHub Actions workflows
for the Lean build and finite certificate replay. The finite inputs and
fail-closed checkers are carried forward from v0.1.0. See the
[README](README.md) for replay commands, model-assisted contributions
and review disclosures. The full supremum and priority remain open.

# v0.1.0 preliminary release

The manuscript proves that the fractional chromatic supremum of finite simple planar graphs without four-cycles is at least 33/10. Each graph in the construction has an outerplanar vertex deletion. The exact depth-two certificate gives a fractional chromatic number of 285/88 for that instance.

The package includes the typeset manuscript, self-contained LaTeX source, and the depth-two graph, weights, attaining set, rational palette and checkers. The README describes the model-assisted proof audits, the finite verification scope and the incomplete literature coverage. The full supremum and priority remain open.
