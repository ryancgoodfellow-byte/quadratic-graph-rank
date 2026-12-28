module
public import RankLab.PerfectColors
public import RankLab.PerfectSlices
public import RankLab.DeletionsSeparation

/-! A single marker deletion leaves a perfect graph. Splitting its coordinate is exact. -/
@[expose] public section
noncomputable section
namespace RankLab.Dense

open Patterns

variable {J G : Type} {L : G → Type}
variable (B : ∀ g, Partition J (L g))
variable [Fintype J] [Fintype G] [∀ g, Fintype (L g)] [Nonempty G] [∀ g, Nonempty (L g)]

/-- Every linear objective on a marker slice is dominated by a stable incidence vector. -/
theorem slice_mem_stab {x : Pt (Node J L)} (hx : x ∈ qstab (graph B))
    (hy : x marker = 0 ∨ x marker = 1) : x ∈ stab (graph B) := by
  classical
  by_contra h
  obtain ⟨f, H, hH, hlt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (stableIncidence (graph B))) (closed_stab _) h
  let e : Node J L → Pt (Node J L) := fun i j => if i = j then 1 else 0
  let r := fun i => f (e i)
  have he (z : Pt (Node J L)) : score r z = f z := by
    have hz : ∑ i, z i • e i = z := by
      funext j
      simp [Finset.sum_apply, e]
    calc
      _ = f (∑ i, z i • e i) := by simp [score,r,map_sum,mul_comm]
      _ = _ := congrArg f hz
  obtain ⟨z,hz,hle⟩ := Slice.dominates B r hx hy
  rw [he, he] at hle
  exact (lt_irrefl H) ((hlt.trans_le hle).trans
    (hH z (subset_convexHull ℝ (stableIncidence (graph B)) hz)))

theorem vertex_exact : vertexExact (graph B) marker := by
  unfold vertexExact
  apply Set.Subset.antisymm
  · exact convexHull_min (fun _ h => slice_mem_stab B h.1 h.2)
      (convex_convexHull ℝ (stableIncidence (graph B)))
  · refine convexHull_mono ?_
    intro x hx
    have hx' : x ∈ qstab (graph B) ∩ lattice _ := by
      rw [qstab_lattice]
      exact hx
    exact ⟨hx'.1,hx.1 marker⟩

theorem perfect_properties (hg : 2 ≤ Fintype.card G) :
    perfectExcept (graph B) marker ∧ colourableOn (graph B) Set.univ (2 * Fintype.card G) ∧
      vertexExact (graph B) marker :=
  ⟨perfect_except B, colour_full B hg, vertex_exact B⟩

end RankLab.Dense
