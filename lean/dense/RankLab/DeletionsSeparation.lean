module
public import RankLab.Concrete
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology

/-! Separation after restriction extends the coefficients by zero. -/
@[expose] public section
noncomputable section
namespace RankLab.Dense

theorem closed_stab {V : Type} [Finite V] (Γ : SimpleGraph V) :
    IsClosed (stab Γ) := by
  have hf : (stableIncidence Γ).Finite := by
    refine (Set.finite_range (fun f : V → Bool => fun i => if f i then (1 : ℝ) else 0)).subset ?_
    intro x hx
    refine ⟨fun i => decide (x i = 1), ?_⟩
    funext i
    rcases hx.1 i with h|h <;> simp [h]
  exact hf.isClosed_convexHull ℝ

theorem extend_support {V : Type} [Fintype V] {Γ : SimpleGraph V} {S : Set V} {x : Pt V}
    (hS : S ≠ Set.univ) (hx : ¬ ∃ z ∈ ih (qstab Γ), ∀ i ∈ S, z i = x i) :
    ∃ (r : Pt V) (H : ℝ), (∃ i, r i = 0) ∧
      (∀ z ∈ stableIncidence Γ, ∑ i, r i * z i ≤ H) ∧ H < ∑ i, r i * x i := by
  classical
  rw [ih_qstab, mem_stab_projection_iff] at hx
  obtain ⟨f, H, hH, hlt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (stableIncidence (Γ.induce S))) (closed_stab _) hx
  let e : V → Pt S := fun i j => if i = j.val then 1 else 0
  have he (z : Pt V) : ∑ i, f (e i) * z i = f (fun j : S => z j.val) := by
    have hz : ∑ i, z i • e i = fun j : S => z j.val := by
      funext j
      simp [Finset.sum_apply, e]
    calc
      _ = f (∑ i, z i • e i) := by simp [map_sum, mul_comm]
      _ = _ := congrArg f hz
  refine ⟨fun i => f (e i), H, ?_, ?_, (he x).symm ▸ hlt⟩
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
      by_contra! h
      exact hS (Set.eq_univ_of_forall h)
    have hz : e i = 0 := by
      funext j
      have hne : i ≠ j.val := fun h => hi (h ▸ j.property)
      simp [e, hne]
    exact ⟨i, by simp [hz]⟩
  · intro z hz
    rw [he]
    apply (hH _ _).le
    apply subset_convexHull ℝ (stableIncidence (Γ.induce S))
    rw [← stableIncidence_projection]
    exact ⟨z, hz, rfl⟩

end RankLab.Dense
