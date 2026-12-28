module
public import RankLab.Bridge
public import RankLab.Graph

/-! Standalone consequence of the F1 score and survival theorems. -/
@[expose] public section
noncomputable section
namespace RankLab

variable {V J G : Type} [Fintype V] [Fintype J] [Fintype G] [Nonempty G]
  {L : G → Type} [∀ g, Fintype (L g)] [∀ g, DecidableEq (L g)]

theorem bare_clique_quadratic
    (Γ : SimpleGraph V) {a : Labels V J L} {B : ∀ g, Patterns.Partition J (L g)}
    {u : ℝ → Pt V} {A : ℝ} (m : ℕ) (hm : 10 ≤ m)
    (ha : 0 < A) (ha1 : A ≤ 1) (big : 4 ≤ A * (32 * m))
    (size : (Fintype.card V : ℝ) ≤ 793 * (32 * m))
    (desc : Described a u) (opts : Options a B (qstab Γ))
    (disc : Discrepancy B A (32*m) ((2:ℝ)^(4*m)/2))
    (start : ∀ d, 0 ≤ d → d ≤ 1 / (2:ℝ)^(2*m) → u d ∈ qstab Γ)
    (outside : ∀ d, 0 < d → u d ∉ stab Γ) :
    Lower cg (qstab Γ) (A / (128 * 793^2) * (Fintype.card V : ℝ)^2) := by
  have line : ∀ w t, val w (u t) = val w (u 0) + t * slope a w := by
    intro w t
    rw [desc w t, desc w 0, zero_mul, add_zero]
  have env : Envelope (qstab Γ) (u 0) (slope a) A (32*m) ((2:ℝ)^(4*m)/2) := by
    intro w
    obtain ⟨z, hz, h⟩ := options_bound desc opts disc w
    exact ⟨z, mass a w, hz, (mass_bounds a w).1, (mass_bounds a w).2, h⟩
  obtain ⟨x, hx, survive⟩ := quadratic_survival m hm ha ha1 big line env start
    (by rw [ih_qstab]; exact outside)
  have bound : A / (128 * 793^2) * (Fintype.card V : ℝ)^2 ≤ A * (32*m)^2 / 128 := by
    calc
      _ ≤ A / (128 * 793^2) * (793 * (32 * (m:ℝ)))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) size 2) (by positivity)
      _ = _ := by ring
  intro k hk eq
  exact hx (eq ▸ survive k (hk.le.trans bound))

end RankLab
