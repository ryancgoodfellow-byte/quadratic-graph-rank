module
public import RankLab.PerfectBounds

/-! Realize the best partial literal assignment together with all profitable eligible jobs. -/
@[expose] public section
noncomputable section
namespace RankLab.Dense.Slice

open Patterns Finset

variable {J G : Type} {L : G → Type}
variable (B : ∀ g, Partition J (L g))

def price (r : Pt (Node J L)) (y : ℝ) (i : J) : ℝ :=
  if y = 0 then max (r (job i)) 0 else 0

theorem price_nonneg (r : Pt (Node J L)) (y : ℝ) (i : J) : 0 ≤ price r y i := by
  unfold price
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem price_pos {r : Pt (Node J L)} {y : ℝ} {i : J} (h : 0 < price r y i) :
    y = 0 ∧ r (job i) = price r y i := by
  unfold price at *
  split at h
  · rename_i he
    exact ⟨he, by rw [ite_eq_left he, max_eq_left (by exact le_of_lt (by simpa using h) : 0 ≤ r (job i))]⟩
  · exact False.elim (lt_irrefl _ h)

theorem earned_bound [Fintype G] (r : Pt (Node J L)) {x : Pt (Node J L)}
    (hx : x ∈ qstab (graph B)) (hy : x marker = 0 ∨ x marker = 1) (i : J) :
    earned B r (price r (x marker)) x i ≤ price r (x marker) i := by
  let p := price r (x marker)
  have h : r (job i) * x (job i) ≤ p i * x (job i) := by
    rcases hy with he|he
    · exact mul_le_mul_of_nonneg_right (by simp [p,price,he]) (hx.1 _)
    · rw [job_zero B hx he, mul_zero, mul_zero]
  unfold earned
  refine (add_le_add_left h _).trans ?_
  rw [← mul_add]
  exact mul_le_of_le_one_right (price_nonneg _ _ _) (job_bound B hx i)

variable [DecidableEq G]

def partialChoice (r : Pt (Node J L)) (y : ℝ) (g : G) (s : L g → Option Bool) :
    Pt (Node J L)
  | .inl i => if 0 < price r y i ∧ s ((B g).part i) ≠ some (!(B g).sign i) then 1 else 0
  | .inr (.inl _) => y
  | .inr (.inr ⟨k,l,b⟩) =>
    if h : k = g then if s (h ▸ l) = some b then 1 else 0 else 0

@[simp] theorem choice_lit (r : Pt (Node J L)) (y : ℝ) (g : G)
    (s : L g → Option Bool) (l : L g) (b : Bool) :
    partialChoice B r y g s (lit g l b) = if s l = some b then 1 else 0 := by
  simp [partialChoice]

theorem choice_other (r : Pt (Node J L)) (y : ℝ) {g k : G} (s : L g → Option Bool)
    (l : L k) (b : Bool) (h : k ≠ g) : partialChoice B r y g s (lit k l b) = 0 := by
  simp [partialChoice,h]

theorem choice_stable (r : Pt (Node J L)) {y : ℝ} (hy : y = 0 ∨ y = 1)
    (g : G) (s : L g → Option Bool) :
    partialChoice B r y g s ∈ stableIncidence (graph B) := by
  let z := partialChoice B r y g s
  have hgroup (k : G) (l : L k) (b : Bool) (h : z (lit k l b) = 1) : k = g :=
    Classical.byContradiction fun hn => zero_ne_one ((choice_other B r y s l b hn).symm.trans h)
  have hsign (l : L g) (b : Bool) (h : z (lit g l b) = 1) : s l = some b :=
    by simpa [z] using h
  have elig (i : J) (h : z (job i) = 1) :
      y = 0 ∧ s ((B g).part i) ≠ some (!(B g).sign i) := by
    simp [z,partialChoice] at h
    exact ⟨(price_pos h.1).1, h.2⟩
  have noedge (i : J) (hi : z (job i) = 1) (k : G) (l : L k) (b : Bool)
      (h : z (lit k l b) = 1) : ¬ (graph B).Adj (job i) (lit k l b) := by
    obtain rfl := hgroup k l b h
    rw [adj_job_lit]
    rintro ⟨rfl,hd⟩
    have hb : b = (!(B k).sign i) := by
      cases b <;> cases e : (B k).sign i <;> first | rfl | exact False.elim (hd e)
    exact (elig _ hi).2 ((hsign _ b h).trans (congrArg some hb))
  constructor
  · rintro (i|(_|⟨k,l,b⟩))
    · change (if 0 < price r y i ∧ s ((B g).part i) ≠ some (!(B g).sign i) then (1:ℝ) else 0) = 0 ∨
        (if 0 < price r y i ∧ s ((B g).part i) ≠ some (!(B g).sign i) then (1:ℝ) else 0) = 1
      split <;> simp
    · exact hy
    · by_cases h : k = g
      · subst k
        rw [choice_lit]
        split <;> simp
      · exact Or.inl (choice_other B _ _ _ _ _ h)
  · rintro (i|(_|⟨k,l,b⟩)) hi (j|(_|⟨a,t,c⟩)) hj _ e
    · exact e
    · exact zero_ne_one ((elig i hi).1.symm.trans hj)
    · exact noedge i hi a t c hj e
    · exact zero_ne_one ((elig j hj).1.symm.trans hi)
    · exact e
    · exact e
    · exact noedge j hj k l b hi e.symm
    · exact e
    · obtain rfl := hgroup k l b hi
      obtain rfl := hgroup a t c hj
      obtain ⟨rfl, hn⟩ := (adj_lit B _ l t b c).mp e
      exact hn (Option.some.inj ((hsign _ _ hi).symm.trans (hsign _ _ hj)))

variable [Fintype G]

theorem choice_earned (r : Pt (Node J L)) (y : ℝ) (g : G) (s : L g → Option Bool) (i : J) :
    earned B r (price r y) (partialChoice B r y g s) i = price r y i := by
  unfold earned blocker
  rw [Fintype.sum_eq_single g]
  · rw [choice_lit]
    by_cases h : s ((B g).part i) = some (!(B g).sign i)
    · simp [partialChoice,h]
    · by_cases hp : 0 < price r y i
      · simpa [partialChoice,h,hp] using (price_pos hp).2
      · have hz := le_antisymm (not_lt.mp hp) (price_nonneg r y i)
        simp [partialChoice,h,hz]
  · intro k hk
    exact choice_other B _ _ _ _ _ hk

variable [∀ g, Fintype (L g)]

theorem choice_gain (w : ∀ g, L g → Bool → ℝ) (r : Pt (Node J L)) (y : ℝ) (g : G)
    (s : L g → Option Bool) :
    gain w (partialChoice B r y g s) = ∑ l, value (w g l) (s l) := by
  unfold gain
  rw [Fintype.sum_eq_single g]
  · refine sum_congr rfl fun l _ => ?_
    simp only [choice_lit]
    rcases s l with _|(_|_) <;> simp [value]
  · intro k hk
    simp [choice_other B r y s _ _ hk]

theorem dominates [Fintype J] [∀ g, DecidableEq (L g)] [Nonempty G] [∀ g, Nonempty (L g)]
    (r : Pt (Node J L)) {x : Pt (Node J L)}
    (hx : x ∈ qstab (graph B)) (hy : x marker = 0 ∨ x marker = 1) :
    ∃ z ∈ stableIncidence (graph B), score r x ≤ score r z := by
  let p := price r (x marker)
  obtain ⟨k,s,h⟩ := gain_bound B hx (adjusted B r p)
  refine ⟨_, choice_stable B r hy k s, ?_⟩
  rw [accounting B r p, accounting B r p, choice_gain]
  apply add_le_add
  · refine sum_le_sum fun i _ => ?_
    rw [choice_earned]
    exact earned_bound B r hx hy i
  · exact add_le_add le_rfl h

end RankLab.Dense.Slice
