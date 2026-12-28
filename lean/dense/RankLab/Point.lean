module
public import RankLab.Bare

/-! Keep the exact surviving point in the conclusion of the earlier
block argument. This retains the identity of the violated inequality. -/
@[expose] public section
noncomputable section
namespace RankLab
variable {ι : Type} [Fintype ι]
theorem quadratic_point {P : Set (Pt ι)} {u : ℝ → Pt ι} {s : Row ι → ℝ}
    {A : ℝ} (m : ℕ) (hm : 10 ≤ m)
    (ha : 0 < A) (ha1 : A ≤ 1) (big : 4 ≤ A * (32 * m))
    (line : ∀ w t, val w (u t) = val w (u 0) + t * s w)
    (gap : Envelope P (u 0) s A (32 * m) ((2:ℝ)^(4*m)/2))
    (start : ∀ d, 0 ≤ d → d ≤ 1 / (2:ℝ)^(2*m) → u d ∈ P)
    : ∀ k : ℕ, (k : ℝ) ≤ A * (32*m)^2 / 128 →
      u (1 / (2:ℝ)^(2*m) / 2^m) ∈ rounds cg P k := by
  let n : ℝ := 32 * m
  let D : ℝ := 1 / (2:ℝ)^(2*m)
  let M : ℝ := (2:ℝ)^(4*m)/2
  let r := 1 - 1 / (A*n)
  let b := ⌊A*n/2⌋₊
  have hmn : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 < n := by dsimp [n]; linarith
  have han : 0 < A*n := mul_pos ha hn
  change 4 ≤ A*n at big
  have hD : 0 < D := by unfold D; positivity
  have hM : 0 < M := by unfold M; positivity
  have hb : (b:ℝ) ≤ A*n/2 := Nat.floor_le (by positivity)
  have hb' : A*n/2 - 1 < (b:ℝ) := Nat.sub_one_lt_floor _
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ han).mpr (by linarith))
  have hr1 : r ≤ 1 := sub_le_self _ (by positivity)
  have loss : 1 ≤ (1-r)*(A*n) := by
    dsimp [r]
    rw [sub_sub_cancel, div_mul_cancel₀ _ han.ne']
  have half : (1:ℝ)/2 ≤ r^b := by
    have hp := one_add_mul_le_pow (a := -(1 / (A*n))) (by linarith [show 0 ≤ 1 - 1 / (A*n) from hr]) b
    rw [← sub_eq_add_neg, mul_neg, ← mul_div_assoc, mul_one] at hp
    have hfrac : (b:ℝ) / (A*n) ≤ 1/2 := (div_le_iff₀ han).mpr (by linarith)
    dsimp [r]
    linarith
  have hscale : 2*n ≤ (2:ℝ)^m := by unfold n; linarith [scale_budget m hm]
  have h2 : 2*n ≤ (2:ℝ)^(2*m) :=
    hscale.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hda : D ≤ A := (div_le_iff₀ (by positivity : (0:ℝ) < 2^(2*m))).mpr
    (by linarith [mul_le_mul_of_nonneg_left h2 ha.le])
  have hdq : D ≤ 1/4 := (div_le_iff₀ (by positivity : (0:ℝ) < 2^(2*m))).mpr
    (by dsimp [n] at h2; linarith)
  have stop : A*n * 2^m ≤ D*M := by
    have ht : A*n ≤ n := mul_le_of_le_one_left hn.le ha1
    have ident : D*M = (2:ℝ)^m * 2^m / 2 := by
      unfold D M
      rw [show 4*m = 2*m + 2*m by omega, pow_add, show 2*m = m+m by omega, pow_add]
      field_simp
    rw [ident]
    linarith [mul_le_mul_of_nonneg_right (show 2*(A*n) ≤ 2^m by linarith)
      (show (0:ℝ) ≤ 2^m by positivity)]
  have h := cg_blocks line gap ha hn.le hM.le hD.le hda hdq hr hr1 loss half start m stop
  intro k hk
  have hkb : k ≤ m*b := by
    have hl : A*(32*(m:ℝ))^2/128 ≤ (m:ℝ)*b := by
      unfold n at big hb'
      linarith [mul_le_mul_of_nonneg_left (show A*(32*(m:ℝ))/4 ≤ b by linarith)
        (show (0:ℝ) ≤ m by positivity)]
    exact_mod_cast (hk.trans hl)
  exact cg_earlier hkb (h _ (by positivity) le_rfl)

end RankLab

namespace RankLab
variable {ι J G : Type} [Fintype ι] [Fintype J] [Fintype G] [Nonempty G]
  {L : G → Type} [∀ g, Fintype (L g)] [∀ g, DecidableEq (L g)]
  {a : Labels ι J L} {B : ∀ g, Patterns.Partition J (L g)}
  {P : Set (Pt ι)} {u : ℝ → Pt ι} {A : ℝ}

theorem granted_point (m : ℕ) (hm : 10 ≤ m)
    (ha : 0 < A) (ha1 : A ≤ 1) (big : 4 ≤ A * (32 * m))
    (desc : Described a u) (opts : Options a B P)
    (disc : Discrepancy B A (32*m) ((2:ℝ)^(4*m)/2))
    (start : ∀ d, 0 ≤ d → d ≤ 1 / (2:ℝ)^(2*m) → u d ∈ P)
    (proper : ∀ d, 0 ≤ d → d ≤ 1 / (2:ℝ)^(2*m) → ∀ S : Set ι, S ≠ Set.univ →
      ∃ z ∈ ih P, ∀ i ∈ S, z i = u d i)
    (H : ℝ) (cap : (Fintype.card J : ℝ) * H ≤ (2:ℝ)^(2*m)) :
    ∀ k : ℕ, (k:ℝ) ≤ A*(32*m)^2/128 →
      u (1 / (2:ℝ)^(2*m) / 2^m) ∈ rounds cg (Grants P H) k := by
  have line : ∀ w t, val w (u t) = val w (u 0) + t * slope a w := by
    intro w t
    rw [desc w t, desc w 0, zero_mul, add_zero]
  have env : Envelope (Grants P H) (u 0) (slope a) A (32*m) ((2:ℝ)^(4*m)/2) := by
    intro w
    obtain ⟨z, hz, h⟩ := options_bound desc opts disc w
    exact ⟨z, mass a w, grants_point hz, (mass_bounds a w).1, (mass_bounds a w).2, h⟩
  have init : ∀ d, 0 ≤ d → d ≤ 1 / (2:ℝ)^(2*m) → u d ∈ Grants P H := by
    intro d hd hd'
    refine ⟨start d hd hd', proper d hd hd', ?_⟩
    intro w hw
    have hm' : mass a w ≤ (2:ℝ)^(2*m) := by
      have hn : 0 ≤ H := (abs_nonneg _).trans (hw a.marker)
      apply le_trans _ cap
      simpa [mass] using (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
        show max (sales a w j) 0 ≤ H from
          max_le ((le_abs_self _).trans (hw (a.job j))) hn))
    have hpow : (2:ℝ)^(2*m) ≤ 2^(4*m) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdA : d ≤ A := by
      have hs : 64 * (m:ℝ) ≤ (2:ℝ)^(2*m) :=
        (scale_budget m hm).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      apply hd'.trans
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hs ha.le]
    apply initial_price desc opts disc w hd hdA
    · linarith
    · have h := mul_le_mul_of_nonneg_left hm' hd
      linarith [(le_div_iff₀ (by positivity : (0:ℝ) < 2^(2*m))).mp hd']
  exact quadratic_point m hm ha ha1 big line env init

end RankLab
