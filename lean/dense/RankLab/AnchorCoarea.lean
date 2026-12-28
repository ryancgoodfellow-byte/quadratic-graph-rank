module
public import RankLab.AnchorExpand

/-! Finite coarea by removing the smallest positive level. -/
@[expose] public section
noncomputable section

namespace RankLab.Anchor

open Finset

variable {n : ℕ}

/-- Choose the first value for which at most half the entries lie strictly above it. -/
theorem median_exists (hn : 0 < n) (b : Fin n → ℝ) :
    ∃ t : ℝ, 2 * #{i | t < b i} ≤ n ∧ 2 * #{i | b i < t} ≤ n := by
  let U (t : ℝ) := univ.filter fun i => t < b i
  let T := univ.filter fun i => 2 * #(U (b i)) ≤ n
  have ht : T.Nonempty := by
    obtain ⟨i, _, hi⟩ := exists_max_image univ b ⟨⟨0,hn⟩, mem_univ _⟩
    have h : U (b i) = ∅ := by
      ext j
      simp [U, not_lt_of_ge (hi j (mem_univ _))]
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, by simp [h]⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image T b ht
  refine ⟨b i, (mem_filter.mp hi).2, ?_⟩
  by_contra! h
  let L := univ.filter fun j => b j < b i
  change n < 2 * #L at h
  obtain ⟨j, hj, hjmax⟩ := exists_max_image L b (card_pos.mp (by omega))
  have hsub : U (b j) ⊆ univ.filter (fun k => ¬ b k < b i) := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, fun hki => (hjmax k (mem_filter.mpr
      ⟨mem_univ _, hki⟩)).not_gt (mem_filter.mp hk).2⟩
  have hc : #L + #{k | ¬ b k < b i} = n := by
    simpa only [L, card_univ, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := univ) (fun k => b k < b i)
  have hle := card_le_card hsub
  have hjT : j ∈ T := mem_filter.mpr ⟨mem_univ _, by omega⟩
  exact (hmin j hjT).not_gt (mem_filter.mp hj).2

theorem sum_mask {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (d : ℝ) :
    (∑ i, if i ∈ S then d else (0 : ℝ)) = (#S : ℝ) * d := by
  rw [← sum_filter]
  simp

def posSet (x : Fin n → ℝ) := univ.filter fun i => 0 < x i

@[simp] theorem mem_posSet {x : Fin n → ℝ} {i : Fin n} :
    i ∈ posSet x ↔ 0 < x i := by simp [posSet]

def dropSum (p : Draw n) (x : Fin n → ℝ) : ℝ :=
  ∑ a : Arrow n, max (x a.2 - x (p a.1 a.2)) 0

theorem coarea (p : Draw n) (hp : Expands p) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : 2 * #(posSet x) ≤ n) : ∑ i, x i ≤ dropSum p x := by
  induction hk : #(posSet x) using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hS : (posSet x).Nonempty
    · obtain ⟨j, hj, hmin⟩ := exists_min_image _ x hS
      let S := posSet x
      let d := x j
      have hd : 0 < d := mem_posSet.mp hj
      let y := fun i => x i - (if i ∈ S then d else 0)
      have hy (i) : 0 ≤ y i := by
        unfold y
        split
        · exact sub_nonneg.mpr (hmin i ‹_›)
        · simpa using hx i
      have hzero (i) (hi : i ∉ S) : x i = 0 :=
        le_antisymm (le_of_not_gt (fun he => hi (mem_posSet.mpr he))) (hx i)
      have hz (i) (hi : i ∉ S) : y i = 0 := by simp [y, hi, hzero i hi]
      have hsub : posSet y ⊆ S := by
        intro i hi
        by_contra h
        exact (mem_posSet.mp hi).ne (hz i h).symm
      have hlt : #(posSet y) < #S := by
        apply card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨j,hj,?_⟩)
        have hj' : j ∈ S := hj
        simp [y, hj', d]
      have ih' := ih _ (hlt.trans_eq hk) y (fun i => hy i)
        (Nat.le_trans (Nat.mul_le_mul_left _ hlt.le) hs) rfl
      have hstep (a : Arrow n) :
          max (x a.2 - x (p a.1 a.2)) 0 = max (y a.2 - y (p a.1 a.2)) 0 +
            (if a ∈ outgoing p S then d else 0) := by
        rcases a with ⟨g,i⟩
        by_cases hi : i ∈ S
        · by_cases hv : p g i ∈ S
          · simp [outgoing, arrows, hi, hv, y]
          · simp [outgoing, arrows, hi, hv, hzero _ hv, hz _ hv,
              max_eq_left (hx i), max_eq_left (hy i)]
            simp [y, hi]
        · simp [outgoing, arrows, hi, hzero _ hi, hz _ hi, hx, hy]
      have he : dropSum p x = dropSum p y + (#(outgoing p S) : ℝ) * d := by
        unfold dropSum
        rw [sum_congr rfl (fun a _ => hstep a), sum_add_distrib, sum_mask]
      have hv : ∑ i, x i = ∑ i, y i + (#S : ℝ) * d := by
        unfold y
        rw [sum_sub_distrib, sum_mask, sub_add_cancel]
      rw [he, hv]
      exact add_le_add ih' (mul_le_mul_of_nonneg_right (by exact_mod_cast hp S hs) hd.le)
    · have hz (i) : x i = 0 := by
        exact le_antisymm (le_of_not_gt fun hi => hS ⟨i, mem_posSet.mpr hi⟩) (hx i)
      simp [hz, dropSum]

theorem split_abs (a b : ℝ) :
    |a - b| = max (a - b) 0 + max (b - a) 0 := by
  rcases le_total a b with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub, zero_add]
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h), add_zero]

theorem drop_le (a b : ℝ) : max (max a 0 - max b 0) 0 ≤ max (a - b) 0 := by
  refine max_le ?_ (le_max_right _ _)
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left (a - b) 0, le_max_left b 0])
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

/-- Layer the positive and negative deviations separately. Each directed
edge contributes only its positive drop on each side of the median. -/
theorem comparison (hn : 0 < n) (p : Draw n) (hp : Expands p) (b : Fin n → ℝ) :
    ∃ t : ℝ, (∑ i, |b i - t|) ≤ ∑ g, ∑ i, |b i - b (p g i)| := by
  obtain ⟨t, hl, hr⟩ := median_exists hn b
  let x := fun i => max (b i - t) 0
  let y := fun i => max (t - b i) 0
  have hx : 2 * #(posSet x) ≤ n := by simpa [posSet, x] using hl
  have hy : 2 * #(posSet y) ≤ n := by simpa [posSet, y] using hr
  refine ⟨t, ?_⟩
  calc
    _ = ∑ i, x i + ∑ i, y i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => split_abs _ _)
    _ ≤ dropSum p x + dropSum p y :=
      add_le_add (coarea p hp x (fun _ => le_max_right _ _) hx)
        (coarea p hp y (fun _ => le_max_right _ _) hy)
    _ ≤ ∑ a : Arrow n, |b a.2 - b (p a.1 a.2)| := by
      unfold dropSum
      rw [← sum_add_distrib]
      refine sum_le_sum fun ⟨g,i⟩ _ => ?_
      rw [split_abs]
      apply add_le_add
      · simpa only [sub_sub_sub_cancel_right] using drop_le (b i - t) (b (p g i) - t)
      · simpa only [sub_sub_sub_cancel_left] using drop_le (t - b i) (t - b (p g i))
    _ = _ := Fintype.sum_prod_type _

end RankLab.Anchor
