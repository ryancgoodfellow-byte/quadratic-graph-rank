module
public import RankLab.Core
public import Mathlib.Tactic.FieldSimp

/-! Complementary choices in a group of signed parts. -/
@[expose] public section
noncomputable section
namespace RankLab.Patterns

variable {J L : Type}

/-- Each job has one part and a sign within it. Empty parts are allowed. -/
structure Partition (J L : Type) where
  part : J → L
  sign : J → Bool

def polarity (b : Bool) : ℝ := if b then 1 else -1

/-- The matrix entry in row l and column i. -/
def entry [DecidableEq L] (B : Partition J L) (l : L) (i : J) : ℝ :=
  if B.part i = l then polarity (B.sign i) else 0

def available (B : Partition J L) (s : L → Bool) (i : J) : ℝ :=
  if s (B.part i) = B.sign i then 1 else 0

variable [Fintype J] [Fintype L] [DecidableEq L]

def residual (B : Partition J L) (p : J → ℝ) (l : L) : ℝ :=
  ∑ i, entry B l i * p i

def preferred (B : Partition J L) (p : J → ℝ) (l : L) : Bool :=
  decide (0 ≤ residual B p l)

omit [Fintype J] in
lemma column (B : Partition J L) (s : L → Bool) (i : J) :
    2 * available B s i = 1 + ∑ l, polarity (s l) * entry B l i := by
  simp only [entry, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold available
  cases s (B.part i) <;> cases B.sign i <;> norm_num [polarity]

lemma job_sum (B : Partition J L) (p : J → ℝ) :
    2 * (∑ i, available B (preferred B p) i * p i) =
      (∑ i, p i) + ∑ l, |residual B p l| := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, column, add_mul, one_mul, Finset.sum_mul]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  change polarity (preferred B p l) * residual B p l = _
  by_cases h : 0 ≤ residual B p l
  · simp [preferred, polarity, h, abs_of_nonneg h]
  · simp [preferred, polarity, h, abs_of_neg (lt_of_not_ge h)]

def buy (B : Partition J L) (p : J → ℝ) (r : L → Bool → ℝ) (s : L → Bool) : ℝ :=
  (∑ i, available B s i * p i) + ∑ l, r l (s l)

def decline (r : L → Bool → ℝ) (y : ℝ) (s : L → Bool) : ℝ :=
  y + ∑ l, r l (s l)

/-- Twice the sum of the two scores. Literal prices and y can have either sign. -/
lemma pair_sum (B : Partition J L) (p : J → ℝ) (r : L → Bool → ℝ) (y : ℝ) :
    2 * (buy B p r (preferred B p) + decline r y (fun l => !(preferred B p l))) =
      (∑ i, p i) + (∑ l, |residual B p l|) + 2 * y +
      2 * ∑ l, (r l true + r l false) := by
  have hr : (∑ l, r l (preferred B p l)) + (∑ l, r l (!(preferred B p l))) =
      ∑ l, (r l true + r l false) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    cases preferred B p l <;> simp [add_comm]
  unfold buy decline
  linarith only [job_sum B p, hr]

variable {G : Type} [Fintype G] [Nonempty G]
  {Parts : G → Type} [∀ g, Fintype (Parts g)] [∀ g, DecidableEq (Parts g)]

def baseline (p : J → ℝ) (r : ∀ g, Parts g → Bool → ℝ) (y : ℝ) : ℝ :=
  (∑ i, p i) / 4 + y / 2 +
    (∑ g, ∑ l, (r g l true + r g l false)) / (2 * Fintype.card G)

def surplus (B : ∀ g, Partition J (Parts g)) (p : J → ℝ) : ℝ :=
  (∑ g, ∑ l, |residual (B g) p l|) / (4 * Fintype.card G)

/-- One of the actual paired choices attains at least the mean of all 2h scores. -/
theorem exists_pattern (B : ∀ g, Partition J (Parts g)) (p : J → ℝ)
    (r : ∀ g, Parts g → Bool → ℝ) (y : ℝ) :
    ∃ (g : G) (s : Parts g → Bool),
      baseline p r y + surplus B p ≤ buy (B g) p (r g) s ∨
      baseline p r y + surplus B p ≤ decline (r g) y (fun l => !(s l)) := by
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha : (∑ _g : G, 4 * (baseline p r y + surplus B p)) =
      ∑ g, 2 * (buy (B g) p (r g) (preferred (B g) p) +
        decline (r g) y (fun l => !(preferred (B g) p l))) := by
    simp_rw [pair_sum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, baseline, surplus]
    field_simp
    ring
  obtain ⟨g, _, hg⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty ha.le
  refine ⟨g, preferred (B g) p, ?_⟩
  apply or_iff_not_imp_left.mpr
  intro h
  linarith only [hg, lt_of_not_ge h]

/-- With negative job prices, omit precisely the negative-price jobs.
The correction to the baseline is a quarter of their total absolute price. -/
theorem signed_pattern (B : ∀ g, Partition J (Parts g)) (p : J → ℝ)
    (r : ∀ g, Parts g → Bool → ℝ) (y : ℝ) :
    let q := fun i => max (p i) 0
    let target := baseline p r y + ((∑ i, q i) - ∑ i, p i) / 4 + surplus B q
    ∃ (g : G) (s : Parts g → Bool),
      target ≤ (∑ i, (if 0 ≤ p i then available (B g) s i else 0) * p i) +
        ∑ l, r g l (s l) ∨
      target ≤ decline (r g) y (fun l => !(s l)) := by
  intro q target
  have ht : target = baseline q r y + surplus B q := by
    unfold target baseline
    ring
  rw [ht]
  obtain ⟨g, s, h⟩ := exists_pattern B q r y
  refine ⟨g, s, h.imp_left ?_⟩
  intro hbuy
  have he : ∀ i, (if 0 ≤ p i then available (B g) s i else 0) * p i =
      available (B g) s i * q i := by
    intro i
    by_cases hp : 0 ≤ p i
    · simp [hp, q]
    · simp [hp, q, max_eq_right (le_of_not_ge hp)]
  simp_rw [he]
  exact hbuy

/-- The second bound of (6), conditional on the real matrix estimate (3). -/
theorem surplus_lower (B : ∀ g, Partition J (Parts g)) (p : J → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hc : Fintype.card G ≤ 131)
    (hB : R / 3 ≤ ∑ g, ∑ l, |residual (B g) p l|) :
    R / 1572 ≤ surplus B p := by
  have hpos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card G : ℝ) ≤ 131 := by exact_mod_cast hc
  unfold surplus
  rw [le_div_iff₀ (by positivity)]
  linarith only [hB, mul_le_mul_of_nonneg_left hcard hR]

/-- Every common upper bound on the two families of scores obeys (6). -/
theorem support_gap (B : ∀ g, Partition J (Parts g)) (p : J → ℝ)
    (r : ∀ g, Parts g → Bool → ℝ) (y H : ℝ)
    (hb : ∀ g s, buy (B g) p (r g) s ≤ H)
    (hd : ∀ g s, decline (r g) y s ≤ H) :
    surplus B p ≤ H - baseline p r y := by
  obtain ⟨g, s, h⟩ := exists_pattern B p r y
  rw [le_sub_iff_add_le, add_comm]
  exact h.elim (fun h' => h'.trans (hb g s))
    (fun h' => h'.trans (hd g (fun l => !(s l))))

end RankLab.Patterns
