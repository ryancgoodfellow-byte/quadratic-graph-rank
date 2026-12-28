module
public import RankLab.Core
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.FieldSimp

/-!
The segment need not be axis aligned. A bound for small positive prices
plus the exact discount when negative prices are removed is sufficient.
The factor two in the price cutoff absorbs arbitrary cancellation.
-/
@[expose] public section
noncomputable section
namespace RankLab

variable {ι : Type} [Fintype ι]

/-- For a graph, T is the sum of the positive job prices and s is the
signed sum. A baseline job mean of 1/4 gives the first term. -/
def Envelope (P : Set (Pt ι)) (x : Pt ι) (s : Row ι → ℝ) (A n M : ℝ) : Prop :=
  ∀ w : Row ι, ∃ (z : Pt ι) (T : ℝ), z ∈ P ∩ lattice ι ∧ 0 ≤ T ∧ s w ≤ T ∧
    val w x + (T - s w) / 4 +
      (if T ≤ 2 * M then A * min T n else 0) ≤ val w z

/-- If the integer comparison does not pay for the new height, the
previous height times the signed slope is at least A n. -/
theorem price_dichotomy {V H T S d D A n M : ℝ}
    (ha : 0 < A) (hn : 0 ≤ n) (hd : 0 ≤ d) (hdD : d ≤ D)
    (hD : D ≤ A) (hquarter : D ≤ 1/4) (hs : A*n ≤ D*M)
    (ht : 0 ≤ T) (hST : S ≤ T)
    (h : V + (T-S)/4 + (if T ≤ 2*M then A * min T n else 0) ≤ H) :
    V + d*S ≤ H ∨ A*n ≤ D*S := by
  have hDT := mul_le_mul_of_nonneg_right hdD ht
  have hdS := mul_le_mul_of_nonneg_left hST hd
  split at h
  · by_cases hsmall : T ≤ n
    · rw [min_eq_left hsmall] at h
      left
      linarith [mul_le_mul_of_nonneg_right hD ht]
    · rw [min_eq_right (le_of_not_ge hsmall)] at h
      by_cases hneg : S ≤ 0
      · left
        linarith [mul_nonpos_of_nonneg_of_nonpos hd hneg, mul_nonneg ha.le hn]
      · by_cases hpay : V + d*S ≤ H
        · exact Or.inl hpay
        right
        linarith [mul_le_mul_of_nonneg_right hdD (le_of_not_ge hneg)]
  · rename_i hbig
    by_cases hlarge : M ≤ S
    · exact Or.inr (hs.trans (mul_le_mul_of_nonneg_left hlarge (hd.trans hdD)))
    left
    by_cases hneg : S ≤ 0
    · linarith [mul_nonpos_of_nonneg_of_nonpos hd hneg]
    linarith [mul_le_mul_of_nonneg_right (hdD.trans hquarter) (le_of_not_ge hneg)]

/-- A whole interval survives each step. No assumption about
downward closure, convexity of P or an attained real optimum. -/
theorem cg_interval_step {P : Set (Pt ι)} {u : ℝ → Pt ι} {s : Row ι → ℝ}
    {A n M D r : ℝ} {k : ℕ}
    (line : ∀ w t, val w (u t) = val w (u 0) + t * s w)
    (gap : Envelope P (u 0) s A n M)
    (ha : 0 < A) (hn : 0 ≤ n) (hD : 0 ≤ D) (ht : D ≤ A) (hq : D ≤ 1/4)
    (stop : A*n ≤ D*M) (_hr : 0 ≤ r) (hr1 : r ≤ 1) (loss : 1 ≤ (1-r)*(A*n))
    (old : ∀ d, 0 ≤ d → d ≤ D → u d ∈ rounds cg P k) :
    ∀ d, 0 ≤ d → d ≤ r*D → u d ∈ rounds cg P (k+1) := by
  intro d hd hdr
  have hdD : d ≤ D := hdr.trans (mul_le_of_le_one_left hD hr1)
  refine ⟨old d hd hdD, ?_⟩
  intro w b hb
  obtain ⟨z, T, hz, hT, hwT, hv⟩ := gap w
  rw [line w d]
  rcases price_dichotomy ha hn hd hdD ht hq stop hT hwT hv with paid | large
  · exact paid.trans (floor_cover (hb z (cg_lattice hz.1 hz.2 k)) (val_int w hz.2))
  · have hpos : 0 < A*n := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr1) h]
    have hs : 0 ≤ s w := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hD h.le]
    have hcost := loss.trans (mul_le_mul_of_nonneg_left large (sub_nonneg.mpr hr1))
    have hprev := hb (u D) (old D hD le_rfl)
    rw [line w D] at hprev
    linarith [mul_le_mul_of_nonneg_right hdr hs, Int.lt_floor_add_one b]

/-- b rounds cost at most half the height. -/
theorem cg_blocks {P : Set (Pt ι)} {u : ℝ → Pt ι} {s : Row ι → ℝ}
    {A n M D r : ℝ} {b : ℕ}
    (line : ∀ w t, val w (u t) = val w (u 0) + t * s w)
    (gap : Envelope P (u 0) s A n M)
    (ha : 0 < A) (hn : 0 ≤ n) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (ht : D ≤ A) (hq : D ≤ 1/4)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (loss : 1 ≤ (1-r)*(A*n)) (half : 1/2 ≤ r^b)
    (start : ∀ d, 0 ≤ d → d ≤ D → u d ∈ P)
    (m : ℕ) (stop : A*n * 2^m ≤ D*M) :
    ∀ d, 0 ≤ d → d ≤ D / 2^m → u d ∈ rounds cg P (m*b) := by
  induction m with
  | zero => simpa [rounds] using start
  | succ m ih =>
    have h2 : (0:ℝ) < 2^m := by positivity
    rw [pow_succ] at stop
    have hprev := ih (by linarith [mul_nonneg (mul_nonneg ha.le hn) h2.le])
    let E := D / 2^m
    have he : 0 ≤ E := div_nonneg hD h2.le
    have heD : E ≤ D := div_le_self hD (one_le_pow₀ (by norm_num))
    have hs : A*n ≤ (E/2)*M := by
      dsimp [E]
      rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact stop
    have aux : ∀ i : ℕ, i ≤ b → ∀ d, 0 ≤ d → d ≤ r^i * E →
        u d ∈ rounds cg P (m*b+i) := by
      intro i
      induction i with
      | zero =>
        intro _
        simpa [E] using hprev
      | succ i hi =>
        intro hib
        have hib' : i ≤ b := Nat.le_of_succ_le hib
        have hlow : 1/2 ≤ r^i := half.trans (pow_le_pow_of_le_one hr hr1 hib')
        have hil : r^i * E ≤ D :=
          (mul_le_of_le_one_left he (pow_le_one₀ hr hr1)).trans heD
        have hiS : A*n ≤ r^i * E * M :=
          hs.trans (mul_le_mul_of_nonneg_right
            (by linarith [mul_le_mul_of_nonneg_right hlow he] : E/2 ≤ r^i*E) hM)
        simp only [pow_succ', mul_assoc, ← Nat.add_assoc]
        exact cg_interval_step line gap ha hn (by positivity) (hil.trans ht)
          (hil.trans hq) hiS hr hr1 loss (hi hib')
    intro d hd hdd
    rw [Nat.succ_mul]
    apply aux b le_rfl d hd
    rw [pow_succ, ← div_div] at hdd
    exact hdd.trans (by linarith [mul_le_mul_of_nonneg_right half he] : E/2 ≤ r^b*E)

lemma scale_budget (m : ℕ) (hm : 10 ≤ m) : 64 * (m : ℝ) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : (10:ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ, Nat.cast_succ]
    linarith

/-- Specialize to n = 32m and L = 2^(2m). The price hypothesis reaches
2^(4m). Every k up to A n²/128 has the same exterior witness. -/
theorem quadratic_survival {P : Set (Pt ι)} {u : ℝ → Pt ι} {s : Row ι → ℝ}
    {A : ℝ} (m : ℕ) (hm : 10 ≤ m)
    (ha : 0 < A) (ha1 : A ≤ 1) (big : 4 ≤ A * (32 * m))
    (line : ∀ w t, val w (u t) = val w (u 0) + t * s w)
    (gap : Envelope P (u 0) s A (32 * m) ((2:ℝ)^(4*m)/2))
    (start : ∀ d, 0 ≤ d → d ≤ 1 / (2:ℝ)^(2*m) → u d ∈ P)
    (outside : ∀ d, 0 < d → u d ∉ ih P) :
    ∃ x, x ∉ ih P ∧ ∀ k : ℕ, (k : ℝ) ≤ A * (32*m)^2 / 128 → x ∈ rounds cg P k := by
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
  refine ⟨u (D / 2^m), outside _ (by positivity), ?_⟩
  intro k hk
  have hkb : k ≤ m*b := by
    have hl : A*(32*(m:ℝ))^2/128 ≤ (m:ℝ)*b := by
      unfold n at big hb'
      linarith [mul_le_mul_of_nonneg_left (show A*(32*(m:ℝ))/4 ≤ b by linarith)
        (show (0:ℝ) ≤ m by positivity)]
    exact_mod_cast (hk.trans hl)
  exact cg_earlier hkb (h _ (by positivity) le_rfl)

end RankLab
