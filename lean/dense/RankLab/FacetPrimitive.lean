module
public import RankLab.Facet

/-! Primitive dyadic scaling. Integrality of the job coordinates suffices,
since balanced parts realize every remaining coefficient by a sum. -/
@[expose] public section
noncomputable section
namespace RankLab

private theorem odd_divisor (k z : ℤ) (hz : Odd z) (hk : k ∣ z)
    (n : ℕ) (hp : k ∣ (2 : ℤ)^n) : k ∣ 1 := by
  obtain ⟨a, rfl⟩ := hz
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    apply ih
    have h := dvd_sub (dvd_mul_of_dvd_right hk ((2 : ℤ)^n)) (dvd_mul_of_dvd_left hp a)
    rw [show (2 : ℤ)^n * (2*a+1) - 2^(n+1)*a = 2^n by ring] at h
    exact h

theorem primitive_of_odd {V : Type} (r : Pt V) (c : ℝ) (n : ℕ)
    (hr : ∀ v, ∃ z : ℤ, 2^n * r v = z)
    (hc : ∃ z : ℤ, 2^n * c = z)
    (ha : ∃ v, r v = 1)
    (ho : ∃ v, ∃ z : ℤ, Odd z ∧ 2^n * r v = z) :
    PrimitiveAt r c (2^n) := by
  choose w hw using hr
  obtain ⟨d, hd⟩ := hc
  refine ⟨by positivity, w, d, hw, hd, ?_⟩
  intro k hk
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, z, hz, hj⟩ := ho
  have hi' := hw i
  rw [hi, mul_one] at hi'
  have h₁ : (2 : ℤ)^n = w i := by exact_mod_cast hi'
  have h₂ : z = w j := by exact_mod_cast hj.symm.trans (hw j)
  exact odd_divisor k z hz (h₂.symm ▸ hk j) n (h₁.symm ▸ hk i)

namespace Dense
open Patterns
variable {J G : Type} {L : G → Type} (B : ∀ g, Partition J (L g))
variable [Fintype J] [∀ g, DecidableEq (L g)] (q : Pt J)

/-- Scaled prices of single jobs are enough to certify integrality of every subset sum. -/
theorem scaled_sum {α : Type} [Fintype α] {a : ℝ} {p : α → ℝ}
    (h : ∀ i, ∃ z : ℤ, a * p i = z) : ∃ z : ℤ, a * ∑ i, p i = z := by
  choose z hz using h
  exact ⟨∑ i, z i, by simp only [Finset.mul_sum, hz, Int.cast_sum]⟩

theorem integer_credit (n : ℕ) (hbal : ∀ g l, residual (B g) q l = 0)
    (hj : ∀ i, ∃ z : ℤ, 2^n * q i = z) (g : G) (l : L g) :
    ∃ z : ℤ, 2^n * (partMass B q g l / 2) = z := by
  rw [← balanced_credit B q hbal g l true]
  unfold blockedMass
  apply scaled_sum
  intro i
  split
  · exact hj _
  · exact ⟨0, by simp⟩

theorem primitive [Nonempty G] [∀ g, Fintype (L g)]
    (n : ℕ) (hbal : ∀ g l, residual (B g) q l = 0)
    (hj : ∀ i, ∃ z : ℤ, 2^n * q i = z)
    (ha : ∃ i, q i = 1) (ho : ∃ i, ∃ z : ℤ, Odd z ∧ 2^n * q i = z) :
    PrimitiveAt (facetRow B q) (∑ i, q i) (2^n) := by
  apply primitive_of_odd
  · rintro (i|(_|⟨g,l,b⟩))
    · exact hj i
    · let g := Classical.arbitrary G
      have hm : (∑ i, q i)/2 = ∑ l, partMass B q g l / 2 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, total_mass]
      change ∃ z : ℤ, 2^n * ((∑ i, q i)/2) = z
      rw [hm]
      exact scaled_sum (integer_credit B q n hbal hj g)
    · exact integer_credit B q n hbal hj g l
  · exact scaled_sum hj
  · obtain ⟨i, hi⟩ := ha
    exact ⟨job i, hi⟩
  · obtain ⟨i, hi⟩ := ho
    exact ⟨job i, hi⟩

end Dense
end RankLab

