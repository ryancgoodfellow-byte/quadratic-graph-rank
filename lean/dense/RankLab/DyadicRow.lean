module
public import RankLab.Headline
public import RankLab.FacetDimension

/-! The first digit coordinate has full denominator. -/
@[expose] public section
noncomputable section
namespace RankLab.Packing
open RankLab.Dense
variable {n : ℕ}

theorem odd_suffix (v : Pt (Fin n)) (d : Fin n → Bool) (pos : ∀ i, 0 < v i)
    (hd : ∀ i, 2*v i = bit d i + shift v i) (k : ℕ) :
    ∀ i : Fin n, n = i.val+k+1 → ∃ a : ℤ, 2^(k+1) * v i = 2*(a:ℝ)+1 := by
  induction k with
  | zero =>
    intro i hi
    have e := hd i
    rw [show shift v i = 0 by simp [shift,show ¬ i.val+1 < n by omega]] at e
    refine ⟨0,?_⟩
    unfold bit at e
    split at e <;> norm_num <;> linarith [pos i]
  | succ k ih =>
    intro i hi
    let j : Fin n := ⟨i.val+1,by omega⟩
    obtain ⟨a,ha⟩ := ih j (by dsimp [j]; omega)
    have e := hd i
    rw [show shift v i = v j from dite_eq_left (by omega)] at e
    rw [pow_succ _ (k+1),mul_assoc,e,mul_add,ha]
    unfold bit
    split
    · refine ⟨2^k + a,?_⟩
      push_cast
      ring
    · exact ⟨a,by ring⟩

theorem integral_ray (v : Pt (Fin n)) (d : Fin n → Bool) (pos : ∀ i, 0 < v i)
    (hd : ∀ i, 2*v i = bit d i + shift v i) (i : Fin n) :
    ∃ z : ℤ, (2:ℝ)^n * v i = z := by
  obtain ⟨a,ha⟩ := odd_suffix v d pos hd (n-i.val-1) i (by omega)
  refine ⟨2^i.val*(2*a+1),?_⟩
  push_cast
  conv_lhs => arg 1; arg 2; rw [show n = i.val + (n-i.val-1+1) by omega]
  rw [pow_add,mul_assoc,ha]

theorem primitive_row [NeZero n] (v : Pt (Fin n)) (d : Fin n → Bool)
    (pos : ∀ i, 0 < v i) (hd : ∀ i, 2*v i = bit d i + shift v i) (f : Matrix v) :
    PrimitiveAt (facetRow (parts f) (weights v)) (∑ i, weights v i) (2^n) := by
  apply primitive (parts f) (weights v) n (fun g => (f g).balanced)
  · rintro ⟨b,i|i|i⟩
    · exact ⟨2^n,by simp [weights,twice,ray]⟩
    · exact integral_ray v d pos hd i
    · exact integral_ray v d pos hd i
  · exact ⟨(true,.inl 0),rfl⟩
  · obtain ⟨a,ha⟩ := odd_suffix v d pos hd (n-1) 0 (by have hp : 1 ≤ n := NeZero.one_le; simp [Nat.sub_add_cancel hp])
    rw [Nat.sub_add_cancel (NeZero.one_le)] at ha
    refine ⟨(true,.inr (.inl 0)),2*a+1,⟨a,rfl⟩,?_⟩
    push_cast
    exact ha

theorem kernel {v : Pt (Fin n)} {f : Matrix v} (hf : RealBound v f) (p : Pt (Index n))
    (hz : ∀ g l, Patterns.residual (parts f g) p l = 0) :
    ∃ t : ℝ, ∀ j, p j = t * weights v j := by
  obtain ⟨t,ht⟩ := surplus_bound f hf p
  have he : Patterns.surplus (parts f) p = 0 := by simp [Patterns.surplus,hz]
  rw [he] at ht
  refine ⟨t,fun j => sub_eq_zero.mp (abs_nonpos_iff.mp ?_)⟩
  have hi : |p j - t * weights v j| ≤ drift p (weights v) t :=
    Finset.single_le_sum (f := fun i => |p i - t * weights v i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  linarith

end RankLab.Packing
