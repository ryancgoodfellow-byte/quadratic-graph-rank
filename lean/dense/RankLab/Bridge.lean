module
public import RankLab.Survival
public import RankLab.Patterns
public import RankLab.Targets

/-! Buy and decline choices are fixed before a price is tested. -/
@[expose] public section
noncomputable section
namespace RankLab
open Patterns
variable {ι J G : Type} [Fintype ι] [Fintype J] [Fintype G] [Nonempty G]
  {L : G → Type} [∀ g, Fintype (L g)] [∀ g, DecidableEq (L g)]

structure Labels (ι J : Type) {G : Type} (L : G → Type) where
  job : J → ι
  literal : ∀ g, L g → Bool → ι
  marker : ι

variable (a : Labels ι J L) (B : ∀ g, Partition J (L g))

def sales (w : Row ι) (j : J) : ℝ := w (a.job j)
def others (w : Row ι) (g : G) (l : L g) (t : Bool) : ℝ := w (a.literal g l t)
def slope (w : Row ι) := ∑ j, sales a w j
def mass (w : Row ι) := ∑ j, max (sales a w j) 0

def Described (u : ℝ → Pt ι) : Prop :=
  ∀ w t, val w (u t) =
    baseline (sales a w) (others a w) (w a.marker) + t * slope a w

def Options (P : Set (Pt ι)) : Prop :=
  (∀ (g : G) (s : L g → Bool) (I : J → Bool), ∃ z ∈ P ∩ lattice ι,
    ∀ w : Row ι, val w z =
      (∑ j, (if I j then available (B g) s j else 0) * sales a w j) +
        ∑ l, others a w g l (s l)) ∧
  (∀ (g : G) (s : L g → Bool), ∃ z ∈ P ∩ lattice ι,
    ∀ w : Row ι, val w z = decline (others a w g) (w a.marker) s)

def Discrepancy (A n M : ℝ) : Prop :=
  ∀ p : Row J, (∀ j, 0 ≤ p j) → (∑ j, (p j:ℝ)) ≤ 2*M →
    A * min (∑ j, (p j:ℝ)) n ≤ surplus B (fun j => p j)

variable {a B} {P : Set (Pt ι)} {u : ℝ → Pt ι} {A n M : ℝ}

theorem options_bound (desc : Described a u) (opts : Options a B P)
    (disc : Discrepancy B A n M) (w : Row ι) :
    ∃ z ∈ P ∩ lattice ι, val w (u 0) + (mass a w - slope a w)/4 +
      (if mass a w ≤ 2*M then A * min (mass a w) n else 0) ≤ val w z := by
  have h0 := desc w 0
  simp only [zero_mul, add_zero] at h0
  have est : (if mass a w ≤ 2*M then A * min (mass a w) n else 0) ≤
      surplus B (fun j => max (sales a w j) 0) := by
    split
    · rename_i hm
      have h := disc (fun j => max (w (a.job j)) 0) (fun _ => le_max_right _ _)
        (by simpa [mass, sales] using hm)
      simpa [mass, sales] using h
    · unfold surplus; positivity
  obtain ⟨g, s, h⟩ := signed_pattern B (sales a w) (others a w) (w a.marker)
  rw [h0]
  rcases h with hb | hd
  · obtain ⟨z, hz, he⟩ := opts.1 g s (fun j => decide (0 ≤ sales a w j))
    refine ⟨z, hz, ?_⟩
    rw [he]
    simp only [decide_eq_true_eq]
    exact (add_le_add (le_refl _) est).trans hb
  · obtain ⟨z, hz, he⟩ := opts.2 g (fun l => !(s l))
    refine ⟨z, hz, ?_⟩
    rw [he]
    exact (add_le_add (le_refl _) est).trans hd

omit [Fintype ι] [Fintype G] [Nonempty G] [∀ g, Fintype (L g)] [∀ g, DecidableEq (L g)] in
lemma mass_bounds (a : Labels ι J L) (w : Row ι) :
    0 ≤ mass a w ∧ slope a w ≤ mass a w :=
  ⟨Finset.sum_nonneg fun _ _ => le_max_right _ _,
    Finset.sum_le_sum fun _ _ => le_max_left _ _⟩

theorem initial_price (desc : Described a u) (opts : Options a B P)
    (disc : Discrepancy B A n M) (w : Row ι) {d : ℝ}
    (hd : 0 ≤ d) (ha : d ≤ A) (ht : mass a w ≤ 2*M)
    (budget : d * mass a w ≤ A*n) : ∃ z ∈ ih P, val w (u d) ≤ val w z := by
  obtain ⟨z, hz, he⟩ := options_bound desc opts disc w
  rw [desc w 0, zero_mul, add_zero] at he
  simp only [ht, ite_true] at he
  refine ⟨z, subset_convexHull ℝ _ hz, ?_⟩
  rw [desc]
  obtain ⟨hm, hs⟩ := mass_bounds a w
  have h := mul_le_mul_of_nonneg_left hs hd
  rcases le_total (mass a w) n with hmn | hnm
  · rw [min_eq_left hmn] at he
    linarith [mul_le_mul_of_nonneg_right ha hm]
  · rw [min_eq_right hnm] at he
    linarith

lemma grants_point {H : ℝ} {z : Pt ι} (hz : z ∈ P ∩ lattice ι) :
    z ∈ Grants P H ∩ lattice ι := by
  have hi : z ∈ ih P := subset_convexHull ℝ _ hz
  exact ⟨⟨hz.1, fun _ _ => ⟨z, hi, fun _ _ => rfl⟩,
    fun _ _ => ⟨z, hi, le_rfl⟩⟩, hz.2⟩

/-- The price tests at round zero and the entire CG induction are conclusions. -/
theorem granted_quadratic (m : ℕ) (hm : 10 ≤ m)
    (ha : 0 < A) (ha1 : A ≤ 1) (big : 4 ≤ A * (32 * m))
    (desc : Described a u) (opts : Options a B P)
    (disc : Discrepancy B A (32*m) ((2:ℝ)^(4*m)/2))
    (start : ∀ d, 0 ≤ d → d ≤ 1 / (2:ℝ)^(2*m) → u d ∈ P)
    (proper : ∀ d, 0 ≤ d → d ≤ 1 / (2:ℝ)^(2*m) → ∀ S : Set ι, S ≠ Set.univ →
      ∃ z ∈ ih P, ∀ i ∈ S, z i = u d i)
    (outside : ∀ d, 0 < d → u d ∉ ih P)
    (H : ℝ) (cap : (Fintype.card J : ℝ) * H ≤ (2:ℝ)^(2*m)) :
    Lower cg (Grants P H) (A*(32*m)^2/128) ∧ Lower cg P (A*(32*m)^2/128) := by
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
  obtain ⟨x, hx, hk⟩ := quadratic_survival m hm ha ha1 big line env init
    (by rw [grants_ih]; exact outside)
  rw [grants_ih] at hx
  constructor
  · intro k h e
    have hx' := hk k h.le
    rw [e, grants_ih] at hx'
    exact hx hx'
  · intro k h e
    have hx' := rounds_mono (f := cg) (fun _ _ h => cg_mono h)
      (show Grants P H ⊆ P from fun _ hy => hy.1) k (hk k h.le)
    rw [e] at hx'
    exact hx hx'

end RankLab
