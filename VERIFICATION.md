# Dense graph verification

**VERIFIED** for the simultaneous existence theorem in [DenseTheorem](lean/dense/RankLab/DenseTheorem.lean). For the full scope see the [mathematical correspondence](papers/01-quadratic-graph-rank/verification.md). Literature comparisons, the general upper bound and algorithmic interpretations are outside the formal theorem. The optional stronger digit result mentioned in the correspondence is separate and is omitted from this edition.

The graph-only build uses Lean 4.37.1 at `6be762c4573d467cf3159beda61a8e74cc269a36` and Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The [source list](lean/dense/SOURCE.sha256) has SHA-256 `8d6f3ccbc183df8c29b78b8cf266d896550f33d9451619115ecdfc5364793470`. Nine unused definitions were excluded for this edition. The main proof source is unchanged.

A clean local build with pinned external caches, one Lean thread and one BLAS thread passed. All 41 local modules replayed using Lean's own kernel. There were 370 named checks and the transitive traversal visited 29,333 declarations from 816 local roots. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. No partial or unsafe implementation was reachable from a total root. The named report SHA-256 was `095d1f8b16c435569a1814b09441cd90f563debe6e13035307c70ba2bf3f1177`. No independent second kernel, external package rebuild or hosted CI run is claimed.

[Reproduction guide](reproduction/README.md) · [Snapshot checksums](SHA256SUMS)
