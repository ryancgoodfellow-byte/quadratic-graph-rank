module
public import RankLab.Concrete

/-! Validity of the dense inequality and exact separation of the segment. -/
@[expose] public section
noncomputable section
namespace RankLab.Dense
open Patterns

variable {J G : Type} {L : G → Type}
variable (B : ∀ g, Partition J (L g))

/-- In a stable incidence vector all nonzero literals lie in a single group. -/
theorem one_group [Nonempty G] {x : Pt (Node J L)} (hx : x ∈ stableIncidence (graph B)) :
    ∃ g : G, ∀ k : G, k ≠ g → ∀ (l : L k) (b : Bool), x (lit k l b) = 0 := by
  by_cases h : ∃ (g : G) (l : L g) (b : Bool), x (lit g l b) = 1
  · obtain ⟨g,l,b,h⟩ := h
    refine ⟨g, fun k hk t c => (hx.1 _).resolve_right ?_⟩
    intro he
    have e := adj_cross B hk t l c b
    exact hx.2 he h e.ne e
  · push Not at h
    exact ⟨Classical.arbitrary G, fun k _ t c => (hx.1 _).resolve_right (h k t c)⟩

variable [Fintype J] [∀ g, DecidableEq (L g)] (q : J → ℝ)

def partMass (g : G) (l : L g) : ℝ :=
  ∑ i, if (B g).part i = l then q i else 0

def blockedMass (g : G) (l : L g) (b : Bool) : ℝ :=
  ∑ i, if (B g).part i = l ∧ (B g).sign i ≠ b then q i else 0

def facetRow : Pt (Node J L)
  | .inl i => q i
  | .inr (.inl _) => (∑ i, q i)/2
  | .inr (.inr ⟨g,l,_⟩) => partMass B q g l / 2

theorem blocked_eq (g : G) (l : L g) (b : Bool) :
    2 * blockedMass B q g l b =
      partMass B q g l - polarity b * residual (B g) q l := by
  unfold blockedMass partMass Patterns.residual
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (B g).part i = l
  · cases b <;> cases e : (B g).sign i <;> simp [entry, h, e, polarity] <;> ring
  · simp [entry, h]

theorem balanced_credit (hbal : ∀ g l, residual (B g) q l = 0)
    (g : G) (l : L g) (b : Bool) :
    blockedMass B q g l b = partMass B q g l / 2 := by
  have h := blocked_eq B q g l b
  rw [hbal] at h
  linarith

variable [∀ g, Fintype (L g)]

theorem total_mass (g : G) : ∑ l, partMass B q g l = ∑ i, q i := by
  unfold partMass
  rw [Finset.sum_comm]
  simp

theorem blocked_sum (g : G) (x : Pt (Node J L)) (b : Bool) :
    ∑ l, blockedMass B q g l b * x (lit g l b) =
      ∑ i, if (B g).sign i ≠ b then q i * x (lit g ((B g).part i) b) else 0 := by
  simp only [blockedMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : (B g).sign i = b <;> simp [e, ite_mul]

theorem credit_sum (hbal : ∀ g l, residual (B g) q l = 0)
    (g : G) (x : Pt (Node J L)) :
    ∑ l, (partMass B q g l / 2 * x (lit g l true) +
          partMass B q g l / 2 * x (lit g l false)) =
      ∑ i, q i * x (lit g ((B g).part i) (!(B g).sign i)) := by
  have h (b : Bool) := blocked_sum B q g x b
  simp_rw [balanced_credit B q hbal] at h
  rw [Finset.sum_add_distrib, h true, h false, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases (B g).sign i <;> simp

variable [Fintype G]

omit [∀ g, DecidableEq (L g)] in
theorem score_linear (r : Pt (Node J L)) : IsLinearMap ℝ (score r) := by
  constructor
  · intro x y
    simp [score, mul_add, Finset.sum_add_distrib]
  · intro a x
    simp only [score, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem score_point [Nonempty G] (d : ℝ) :
    score (facetRow B q) (point J L d) = (∑ i, q i) + (∑ i, q i) * d := by
  unfold score
  rw [node_sum]
  simp only [facetRow, point, ← add_mul, add_halves,
    ← Finset.sum_mul, total_mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp
  ring


variable [Nonempty G]

theorem valid_incidence (hq : ∀ i, 0 < q i) (hbal : ∀ g l, residual (B g) q l = 0)
    {x : Pt (Node J L)} (hx : x ∈ stableIncidence (graph B)) :
    score (facetRow B q) x ≤ ∑ i, q i := by
  classical
  obtain ⟨g, hg⟩ := one_group B hx
  have hedge {u v} (e : (graph B).Adj u v) : x u + x v ≤ 1 := by
    rcases hx.1 u with hu|hu <;> rcases hx.1 v with hv|hv
    · norm_num [hu,hv]
    · norm_num [hu,hv]
    · norm_num [hu,hv]
    · exact (hx.2 hu hv e.ne e).elim
  unfold score
  rw [node_sum, Finset.sum_eq_single g]
  · simp only [facetRow]
    rcases hx.1 marker with hm|hm
    · rw [hm, mul_zero, zero_add, credit_sum B q hbal, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_add]
      apply mul_le_of_le_one_right (hq i).le
      apply hedge
      rw [adj_job_lit]
      exact ⟨rfl, by simp⟩
    · have hz (i : J) : x (job i) = 0 :=
        (hx.1 _).resolve_right fun hi => hx.2 hi hm (by simp [job, marker]) trivial
      simp only [hm, mul_one, hz, mul_zero, Finset.sum_const_zero, zero_add]
      have h : (∑ l, (partMass B q g l / 2 * x (lit g l true) +
          partMass B q g l / 2 * x (lit g l false))) ≤ (∑ i, q i)/2 := by
        conv_rhs => rw [← total_mass B q g, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro l _
        rw [← mul_add, ← div_eq_mul_inv]
        have hp : 0 ≤ partMass B q g l :=
          Finset.sum_nonneg fun i _ => by split <;> [exact (hq i).le; exact le_rfl]
        exact mul_le_of_le_one_right (by positivity) (hedge ((adj_lit B g l l true false).mpr
          ⟨rfl, by decide⟩))
      linarith only [h]
  · intro k _ hk
    simp [hg k hk]
  · simp

theorem valid (hq : ∀ i, 0 < q i) (hbal : ∀ g l, residual (B g) q l = 0)
    {x : Pt (Node J L)} (hx : x ∈ stab (graph B)) :
    score (facetRow B q) x ≤ ∑ i, q i :=
  convexHull_min (fun _ hy => valid_incidence B q hq hbal hy)
    (convex_halfSpace_le (score_linear (facetRow B q)) (∑ i, q i)) hx

theorem outside [Nonempty J] (hq : ∀ i, 0 < q i)
    (hbal : ∀ g l, residual (B g) q l = 0) (d : ℝ) (hd : 0 < d) :
    point J L d ∉ stab (graph B) := by
  intro hx
  have h := valid B q hq hbal hx
  rw [score_point] at h
  have ht : 0 < ∑ i, q i := Finset.sum_pos (fun i _ => hq i) Finset.univ_nonempty
  exact (lt_add_of_pos_right _ (mul_pos ht hd)).not_ge h

end RankLab.Dense

