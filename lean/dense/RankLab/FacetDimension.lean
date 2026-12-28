module
public import RankLab.FacetPrimitive
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Numerical affine dimensions from the common-equation certificate. -/
@[expose] public section
noncomputable section
namespace RankLab.FullFacet
variable {V : Type} [Fintype V]

private def lin (r : Pt V) : Module.Dual ℝ (Pt V) where
  toFun x := ∑ i, r i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum, mul_left_comm]

private theorem represent (f : Module.Dual ℝ (Pt V)) :
    ∃ w : Pt V, ∀ x, f x = ∑ i, w i * x i := by
  classical
  let e : V → Pt V := fun i j => if i = j then 1 else 0
  refine ⟨fun i => f (e i), fun x => ?_⟩
  have hx : ∑ i, x i • e i = x := by
    funext j
    simp [Finset.sum_apply, e, mul_ite]
  conv_lhs => rw [← hx, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem dimensions (S : Set (Pt V)) (hS : S.Nonempty) (r : Pt V) (c : ℝ)
    (he : ∀ x ∈ S, ∑ i, r i * x i = c)
    (hu : ∀ (w : Pt V) (d : ℝ), (∀ x ∈ S, ∑ i, w i * x i = d) →
      ∃ t : ℝ, ∀ i, w i = t * r i) :
    dim S + Module.finrank ℝ (Submodule.span ℝ {lin r}) = Fintype.card V := by
  obtain ⟨x, hx⟩ := hS
  have hm : (vectorSpan ℝ S).dualAnnihilator = Submodule.span ℝ {lin r} := by
    apply le_antisymm
    · intro f hf
      obtain ⟨w, hw⟩ := represent f
      have h (y : Pt V) (hy : y ∈ S) : ∑ i, w i * y i = f x := by
        rw [← hw]
        have h0 := (Submodule.mem_dualAnnihilator f).mp hf _ (vsub_mem_vectorSpan ℝ hy hx)
        rw [vsub_eq_sub, map_sub] at h0
        exact sub_eq_zero.mp h0
      obtain ⟨t, ht⟩ := hu w (f x) h
      refine Submodule.mem_span_singleton.mpr ⟨t, ?_⟩
      apply LinearMap.ext
      intro y
      change t * (∑ i, r i * y i) = f y
      rw [hw]
      simp only [ht, Finset.mul_sum, mul_assoc]
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_dualAnnihilator]
      suffices h : vectorSpan ℝ S ≤ LinearMap.ker (lin r) from fun _ hv => h hv
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      change lin r (u - v) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr ((he _ hu).trans (he _ hv).symm)
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (vectorSpan ℝ S)
  rw [hm, Module.finrank_pi] at hd
  rwa [dim, direction_affineSpan]

variable {Γ : SimpleGraph V} {r : Pt V} {c : ℝ}

theorem dim_hull (h : FullFacet Γ r c) : dim (stab Γ) = Fintype.card V := by
  obtain ⟨x,hx,_⟩ := h.attained
  have hd := dimensions (stab Γ) ⟨x,hx⟩ 0 0 (by simp) (by
    intro w d hw
    rw [(h.full_dim w d hw).1]
    exact ⟨0, by simp⟩)
  have hz : lin (0 : Pt V) = 0 := by ext y; simp [lin]
  rw [hz, Submodule.span_zero_singleton] at hd
  simpa using hd

theorem dim_tight (h : FullFacet Γ r c) :
    dim {x ∈ stab Γ | ∑ i, r i * x i = c} + 1 = Fintype.card V := by
  obtain ⟨x,hx,hc⟩ := h.attained
  have hn : lin r ≠ 0 := by
    intro e
    change lin r x = c at hc
    rw [e, LinearMap.zero_apply] at hc
    exact h.rhs_pos.ne hc
  have hd := dimensions {y ∈ stab Γ | ∑ i, r i * y i = c} ⟨x,hx,hc⟩ r c
    (fun _ hy => hy.2) (by
      intro w d hw
      obtain ⟨t, ht, _⟩ := h.unique w d fun y hy he => hw y ⟨hy,he⟩
      exact ⟨t, ht⟩)
  rwa [finrank_span_singleton hn] at hd

end RankLab.FullFacet

