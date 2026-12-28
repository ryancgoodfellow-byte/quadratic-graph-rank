module
public import RankLab.Binary

/-! Integral affine pullback. Neither surjectivity nor a face is needed. -/
@[expose] public section
noncomputable section
namespace RankLab
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def IntegralPull (f : Pt ι → Pt κ) : Prop :=
  ∀ w : Row κ, ∃ (v : Row ι) (c : ℤ), ∀ x, val w (f x) = val v x + c

lemma matrix_pull (A : κ → Row ι) (d : Row κ) :
    IntegralPull (fun x j => val (A j) x + d j) := by
  intro w
  refine ⟨fun i => ∑ j, w j * A j i, ∑ j, w j * d j, ?_⟩
  intro x
  simp only [val, mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem cg_transport {P : Set (Pt ι)} {Q : Set (Pt κ)} {f : Pt ι → Pt κ}
    (pull : IntegralPull f) (into : Set.MapsTo f P Q) (k : ℕ) :
    Set.MapsTo f (rounds cg P k) (rounds cg Q k) := by
  induction k with
  | zero => exact into
  | succ k hk =>
    intro x hx
    refine ⟨hk hx.1, ?_⟩
    intro w b hb
    obtain ⟨v, c, e⟩ := pull w
    have h := hx.2 v (b-c) (by
      intro y hy
      exact le_sub_iff_add_le.mpr ((e y).symm.le.trans (hb _ (hk hy))))
    rw [e, ← le_sub_iff_add_le]
    rw [show b - (c:ℝ) = b + ((-c : ℤ) : ℝ) by simp [sub_eq_add_neg], Int.floor_add_intCast, Int.cast_add, Int.cast_neg] at h
    simpa [sub_eq_add_neg] using h

lemma some_row (ι : Type) [Nonempty ι] : ∃ w : Row ι, w ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨fun _ => 1, fun h => one_ne_zero (congrFun h i)⟩

lemma split_sub [Nonempty ι] {P : Set (Pt ι)} (hp : Convex ℝ P) :
    split P ⊆ P := by
  obtain ⟨w, hw⟩ := some_row ι
  exact fun _ hx => convexHull_min
    (show keep P w 0 ⊆ P from fun _ hy => hy.1) hp (hx w hw 0)

/-- A collapsed pullback uses integrality of the translation. -/
theorem split_transport [Nonempty ι] {P : Set (Pt ι)} {Q : Set (Pt κ)}
    (f : Pt ι →ᵃ[ℝ] Pt κ) (pull : IntegralPull f) (hp : Convex ℝ P)
    (into : Set.MapsTo f P Q) (k : ℕ) :
    Set.MapsTo f (rounds split P k) (rounds split Q k) := by
  induction k with
  | zero => exact into
  | succ k hk =>
    intro x hx w _ b
    obtain ⟨v, c, e⟩ := pull w
    by_cases hv : v = 0
    · apply subset_convexHull ℝ _
      refine ⟨hk (split_sub (binary_rounds_convex hp k) hx), ?_⟩
      rw [e, hv, show val (0 : Row ι) x = 0 by simp [val], zero_add]
      rcases le_or_gt c b with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast (show b + 1 ≤ c by omega)
    · have hy : f x ∈ f '' convexHull ℝ (keep (rounds split P k) v (b-c)) :=
        ⟨x, hx v hv (b-c), rfl⟩
      rw [f.image_convexHull] at hy
      refine convexHull_mono ?_ hy
      rintro _ ⟨y, h, rfl⟩
      refine ⟨hk h.1, ?_⟩
      rw [e]
      rcases h.2 with hl | hr
      · rw [Int.cast_sub] at hl
        left; linarith
      · rw [Int.cast_sub] at hr
        right; linarith

/-- The upper side of the split at the floor of a valid bound is empty. -/
theorem split_le_cg [Nonempty ι] {P : Set (Pt ι)} (hp : Convex ℝ P) :
    split P ⊆ cg P := by
  intro x hx
  have hxp := split_sub hp hx
  refine ⟨hxp, ?_⟩
  intro w b hb
  by_cases hw : w = 0
  · exact floor_cover (hb x hxp) ⟨0, by simp [hw, val]⟩
  refine convexHull_min ?_ (convex_halfSpace_le (val_linear w) (⌊b⌋ : ℤ)) (hx w hw ⌊b⌋)
  intro y hy
  exact hy.2.resolve_right (not_le_of_gt ((hb y hy.1).trans_lt (Int.lt_floor_add_one b)))

theorem split_rounds_le_cg [Nonempty ι] {P : Set (Pt ι)} (hp : Convex ℝ P) (k : ℕ) :
    rounds split P k ⊆ rounds cg P k := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k hk =>
    exact Set.Subset.trans (split_le_cg (binary_rounds_convex hp k)) (cg_mono hk)

end RankLab
