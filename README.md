# A quadratic lower bound on Chvátal rank for stable sets

**Ryan Goodfellow** · Ryan.goodfellow@mail.mcgill.ca

[Read the paper](papers/01-quadratic-graph-rank/paper.pdf) · [Source and reading guide](papers/01-quadratic-graph-rank/README.md) · [Proof map](papers/01-quadratic-graph-rank/verification.md) · [Reproduction](reproduction/README.md)

In a conflict graph, an edge marks two actions that cannot both be selected. On the graphs constructed here, making one carefully chosen binary decision and taking the convex hull of the two cases gives the exact hull. Starting with every clique inequality, rounding all valid inequalities with integer coefficients can still require quadratically many rounds.

For unbounded graph orders $N$, this holds on 262-colourable graphs with a perfect vertex deletion. A common point violates a specified facet through all integer rounds $k\le N^2/129571307913216$. It even survives starting with the exact stable-set hull on each proper vertex subset and sharp signed integer bounds up to $2^{N/25376}$ in maximum norm. The distinguishing coordinate is unique for the clique relaxation. With the proper hulls added every coordinate works.

These worst-case results imply no speed improvement for real schedules. [Prior work](papers/01-quadratic-graph-rank/prior-art.md) explains which consequences follow from earlier results. [Limitations](papers/01-quadratic-graph-rank/limitations.md) include the scale of the construction. Worldwide priority remains unresolved.

**Graph edition · 0.1.0-rc.4** · [Verification](VERIFICATION.md) · [AI assistance](AI-DISCLOSURE.md) · [Citation](CITATION.cff) · [Corrections](CONTRIBUTING.md) · [Rights](LICENSE)

## Reuse

The manuscripts and documentation are available under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The original Lean proofs, examples and software use [Apache 2.0](LICENSES/Apache-2.0.txt). See [licensing by file type](LICENSE).
