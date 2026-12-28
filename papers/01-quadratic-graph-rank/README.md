# A quadratic lower bound on Chvátal rank for stable sets

[Read the article](paper.pdf) · [LaTeX](manuscript/graph.tex) · [References](manuscript/graph-refs.tex) · [Lean map](verification.md) · [Prior work](prior-art.md) · [Limits](limitations.md)

A clique inequality says that a mutually conflicting group contributes at most one selected vertex. In these graphs, deciding whether to take a single vertex is enough to recover the stable set hull. Repeatedly rounding every valid inequality with integral coefficients still requires quadratically many rounds.

**Where to start.** Theorem 1 states the simultaneous result. Section 2 builds the system of signed equations. Section 3 turns its equalities into a graph and an explicit facet. Section 4 follows the same segment through many rounding steps. Section 5 checks that its points pass every test granted at the start.

The [small cycle](../../examples/graph.py) explains how an inequality can follow from a single rounding step. The asymptotic construction is an existence proof on a very different scale.
