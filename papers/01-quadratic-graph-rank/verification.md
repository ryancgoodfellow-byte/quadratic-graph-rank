# Lean correspondence · Article 01

**VERIFIED · Theorem 1, dense existence.** Start at [Certificate and dense_family](../../lean/dense/RankLab/DenseTheorem.lean). For every natural $m\ge10^6$ the construction uses $n=32m$ and an actual graph order $6n\le N\le793n$. There is no remaining existence premise for a matrix or graph. All names below are relative to `RankLab`. Shared supporting declarations may prove a more general implication. The paper and Lean organise their intermediate estimates differently.

| Manuscript | Lean declarations |
|---|---|
| Definitions and starts | `qstab`, `stab`, `Grants`, `mem_grants_qstab_iff`, `qstab_next_iff_max`, `grants_next_iff_max` |
| Lemmas 2–4 | `digits_exists`, `anchors_exist`, `Packing.anchor_round`, `Packing.uniform`, `Packing.exists_system` |
| Lemma 5 | `Dense.perfect_properties`, `Dense.vertex_exact`, `Dense.unique_marker` |
| Proposition 6 | `Dense.fullFacet`, `Packing.primitive_row`, `FullFacet.dim_hull`, `FullFacet.dim_tight` |
| Lemmas 7–9 | `Patterns.signed_pattern`, `cg_interval_step`, `quadratic_point` |
| Lemmas 10–12 and Proposition 13 | `initial_price`, `Dense.prices_high`, `Dense.missing_price`, `Dense.deletions` |
| Theorem 1 | `Packing.segment`, `Packing.rank_pair`, `Packing.dense_family`, `Packing.dense_unbounded` |

The [witness predicate](../../lean/dense/RankLab/Threshold.lean) puts the existential point **before** all round numbers, with an inclusive endpoint. The formal rank predicate uses strict comparison. The violation at equality supplies the endpoint when integral. The finite-index `Packing.dense_target` is weaker than the full certificate. It omits uniqueness, the designated facet and the common point.

Both versions keep the 127 matching slots and use the exponential suffix floor. The paper uses sampling without replacement and a level-set integral where the formal development counts switchings and uses finite sums. The separate `polynomial_digits_exists` proof does not identify its witness with the main one. No step in the dense proof uses that extra result. See [limitations](limitations.md) and [reproduction](../../reproduction/README.md).
