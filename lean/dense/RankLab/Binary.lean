module
public import RankLab.Core

/-! Endpoint faces and ordinary split rank in a binary cube. -/
@[expose] public section
noncomputable section
namespace RankLab

variable {ι : Type} [Fintype ι]

lemma binary_rounds_convex {P : Set (Pt ι)} (hp : Convex ℝ P) (k : ℕ) :
    Convex ℝ (rounds split P k) := by
  cases k with
  | zero => exact hp
  | succ k =>
    intro x hx y hy a b ha hb hab w hw t
    exact convex_convexHull ℝ _ (hx w hw t) (hy w hw t) ha hb hab

lemma binary_rounds_subset {P : Set (Pt ι)} (hp : Convex ℝ P)
    (w : Row ι) (hw : w ≠ 0) (k : ℕ) : rounds split P k ⊆ P := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k h =>
    intro x hx
    exact convexHull_min (show keep (rounds split P k) w 0 ⊆ P from
      fun _ hq => h hq.1) hp (hx w hw 0)

lemma endpoint_left {a b x y z : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z = 0 ∨ z = 1)
    (h : a*x + b*y = z) : x = z := by
  rcases hz with rfl | rfl
  · apply le_antisymm _ hx.1
    by_contra! hpos
    linarith [mul_pos ha hpos, mul_nonneg hb hy.1]
  · apply le_antisymm hx.2
    by_contra! hlt
    linarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left hy.2 hb]

omit [Fintype ι] in
/-- On a face fixed by coordinate endpoints, hull membership can use
only the generators on that face. The argument needs no closedness. -/
theorem binary_face_hull {P Q : Set (Pt ι)} (hp : Convex ℝ P)
    (box : ∀ y ∈ P, ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (hq : Q ⊆ P) (F : Set ι) {x : Pt ι} (hx : x ∈ convexHull ℝ Q)
    (ends : ∀ i ∈ F, x i = 0 ∨ x i = 1) :
    x ∈ convexHull ℝ {y ∈ Q | ∀ i ∈ F, y i = x i} := by
  let T := convexHull ℝ {y ∈ Q | ∀ i ∈ F, y i = x i}
  let U := {y ∈ P | (∀ i ∈ F, y i = x i) → y ∈ T}
  have hu : Q ⊆ U := fun y h => ⟨hq h, fun e => subset_convexHull ℝ _ ⟨h,e⟩⟩
  have hconv : Convex ℝ U := by
    intro y hy z hz a b ha hb hab
    rcases ha.eq_or_lt with ha0 | hapos
    · subst a
      simp only [zero_add] at hab
      simpa [hab] using hz
    rcases hb.eq_or_lt with hb0 | hbpos
    · subst b
      simp only [add_zero] at hab
      simpa [hab] using hy
    refine ⟨hp hy.1 hz.1 ha hb hab, ?_⟩
    intro e
    apply convex_convexHull ℝ _ (hy.2 ?_) (hz.2 ?_) ha hb hab
    · intro i hi
      exact endpoint_left hapos hb hab (box y hy.1 i) (box z hz.1 i)
        (ends i hi) (e i hi)
    · intro i hi
      apply endpoint_left hbpos ha ((add_comm b a).trans hab)
        (box z hz.1 i) (box y hy.1 i) (ends i hi)
      rw [add_comm]
      exact e i hi
  exact (convexHull_min hu hconv hx).2 (fun _ _ => rfl)

/-- If the coordinates outside s are already endpoints at x, only
card s more coordinates have to be dealt with in a decomposition. -/
theorem binary_free_coordinates {P : Set (Pt ι)} (hp : Convex ℝ P)
    (box : ∀ y ∈ P, ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (s : Finset ι)
    {x : Pt ι} (hx : x ∈ rounds split P s.card)
    (ends : ∀ i ∉ s, x i = 0 ∨ x i = 1) : x ∈ ih P := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    apply subset_convexHull ℝ _
    refine ⟨?_, fun i => if x i = 0 then 0 else 1, ?_⟩
    · simpa [rounds] using hx
    · funext i
      rcases ends i (by simp) with he | he <;> simp [he]
  | @insert i s his h =>
    rw [Finset.card_insert_of_notMem his] at hx
    let w : Row ι := fun j => if i = j then 1 else 0
    have hw : w ≠ 0 := by
      intro he
      have := congrFun he i
      simp [w] at this
    have eval : ∀ y, val w y = y i := by
      intro y
      simp [val, w]
    have sub : keep (rounds split P s.card) w 0 ⊆ P :=
      fun _ hq => binary_rounds_subset hp w hw s.card hq.1
    have hface := binary_face_hull hp box sub {j | j ∉ insert i s} (hx w hw 0) ends
    refine convexHull_min ?_ (convex_convexHull ℝ _) hface
    rintro y ⟨hy, he⟩
    apply h hy.1
    intro j hj
    by_cases hij : i = j
    · subst j
      have hcut := hy.2
      rw [eval, Int.cast_zero, zero_add] at hcut
      exact hcut.imp (fun hle => le_antisymm hle (box y (sub hy) i).1)
        (fun hge => le_antisymm (box y (sub hy) i).2 hge)
    · have hj' : j ∉ insert i s := by simp [hj, Ne.symm hij]
      rw [he j hj']
      exact ends j hj'

/-- Ordinary pure integer split rank is at most the number of coordinates
for every convex subset of the unit cube, even if the set is empty. -/
theorem binary_split_exact {P : Set (Pt ι)} (hp : Convex ℝ P)
    (box : ∀ y ∈ P, ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    rounds split P (Fintype.card ι) = ih P := by
  apply Set.Subset.antisymm
  · intro x hx
    exact binary_free_coordinates hp box Finset.univ hx (by simp)
  · exact convexHull_min (fun _ h => split_lattice h.1 h.2 _)
      (binary_rounds_convex hp _)

end RankLab
