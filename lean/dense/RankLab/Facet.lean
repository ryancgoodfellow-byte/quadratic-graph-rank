module
public import RankLab.ConcreteFacet

/-! Full-dimensionality and facet certificates by affine equations. -/
@[expose] public section
noncomputable section
namespace RankLab

variable {V : Type} [Fintype V]

/-- The whole hull has only the trivial common affine equation, and all common
affine equations on the exposed face are multiples of its defining equation. -/
structure FullFacet (Γ : SimpleGraph V) (r : Pt V) (c : ℝ) : Prop where
  positive : ∀ i, 0 < r i
  rhs_pos : 0 < c
  valid : ∀ x ∈ stab Γ, ∑ i, r i * x i ≤ c
  attained : ∃ x ∈ stab Γ, ∑ i, r i * x i = c
  full_dim : ∀ (w : Pt V) (d : ℝ),
    (∀ x ∈ stab Γ, ∑ i, w i * x i = d) → w = 0 ∧ d = 0
  unique : ∀ (w : Pt V) (d : ℝ),
    (∀ x ∈ stab Γ, (∑ i, r i * x i) = c → ∑ i, w i * x i = d) →
    ∃ t : ℝ, (∀ i, w i = t * r i) ∧ d = t * c

/-- The integer vector obtained after scaling is primitive even if the
right side is omitted from the gcd. -/
def PrimitiveAt (r : Pt V) (c scale : ℝ) : Prop :=
  0 < scale ∧ ∃ (w : Row V) (d : ℤ), (∀ i, scale * r i = w i) ∧
    scale * c = d ∧ (∀ k : ℤ, (∀ i, k ∣ w i) → k ∣ 1)

theorem stab_full_dim (Γ : SimpleGraph V) (w : Pt V) (d : ℝ)
    (h : ∀ x ∈ stab Γ, ∑ i, w i * x i = d) : w = 0 ∧ d = 0 := by
  classical
  have hz : (0 : Pt V) ∈ stableIncidence Γ := by
    constructor
    · exact fun _ => Or.inl rfl
    · intro i hi
      exact (zero_ne_one hi).elim
  have hd : d = 0 := by simpa using (h 0 (subset_convexHull ℝ _ hz)).symm
  refine ⟨?_, hd⟩
  funext i
  let x : Pt V := fun j => if j = i then 1 else 0
  have hx : x ∈ stableIncidence Γ := by
    constructor
    · intro j
      by_cases hj : j = i <;> simp [x, hj]
    · intro j hj k hk hne
      change x j = 1 at hj
      change x k = 1 at hk
      simp [x] at hj hk
      exact (hne (hj.trans hk.symm)).elim
  simpa [x, mul_ite, hd] using h x (subset_convexHull ℝ _ hx)

namespace Dense
open Patterns
variable {J G : Type} {L : G → Type} (B : ∀ g, Partition J (L g))

def allJobs (J : Type) {G : Type} (L : G → Type) : Pt (Node J L)
  | .inl _ => 1
  | .inr _ => 0

theorem allJobs_stable : allJobs J L ∈ stableIncidence (graph B) := by
  constructor
  · rintro (i|i) <;> simp [allJobs]
  · rintro (i|i) hi (j|j) hj hne he
    · exact he
    · exact zero_ne_one hj
    · exact zero_ne_one hi
    · exact zero_ne_one hi

variable [DecidableEq G] [∀ g, DecidableEq (L g)]

/-- A single literal and all jobs it leaves available. -/
def singleLit (g : G) (l : L g) (b : Bool) : Pt (Node J L)
  | .inl i => if (B g).part i = l ∧ (B g).sign i ≠ b then 0 else 1
  | .inr (.inl _) => 0
  | .inr (.inr y) => if y = ⟨g,l,b⟩ then 1 else 0

theorem singleLit_stable (g : G) (l : L g) (b : Bool) :
    singleLit B g l b ∈ stableIncidence (graph B) := by
  have he (y : Σ k, L k × Bool)
      (h : singleLit B g l b (.inr (.inr y)) = 1) : y = ⟨g,l,b⟩ := by
    simpa [singleLit] using h
  have hn (i : J) (hi : singleLit B g l b (job i) = 1) :
      ¬(graph B).Adj (job i) (lit g l b) := by
    intro e
    simp [singleLit, (adj_job_lit B _ _ _ _).mp e] at hi
  constructor
  · rintro (i|(_|y)) <;> simp only [singleLit] <;> (try split) <;> simp
  · rintro (i|(_|y)) hi (j|(_|z)) hj hne e
    · exact e
    · exact zero_ne_one hj
    · obtain rfl := he z hj
      exact hn i hi e
    · exact zero_ne_one hi
    · exact zero_ne_one hi
    · exact zero_ne_one hi
    · obtain rfl := he y hi
      exact hn j hj e.symm
    · exact zero_ne_one hj
    · exact hne (congrArg (fun a => Sum.inr (Sum.inr a)) ((he y hi).trans (he z hj).symm))

variable [Fintype J] [Fintype G] [∀ g, Fintype (L g)]

omit [DecidableEq G] [∀ g, DecidableEq (L g)] in
theorem score_allJobs (w : Pt (Node J L)) : score w (allJobs J L) = ∑ i, w (job i) := by
  unfold score
  rw [node_sum]
  simp [allJobs]

theorem score_singleLit (w : Pt (Node J L)) (g : G) (l : L g) (b : Bool) :
    score w (singleLit B g l b) =
      (∑ i, w (job i)) - blockedMass B (fun i => w (job i)) g l b + w (lit g l b) := by
  unfold score blockedMass
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [singleLit, job]
    split <;> simp
  · simp [singleLit, mul_ite, lit]

omit [Fintype J] [Fintype G] [∀ g, Fintype (L g)] [∀ g, DecidableEq (L g)] in
theorem decline_stable (g : G) (s : L g → Bool) :
    pattern g s (fun _ => 0) 1 ∈ stableIncidence (graph B) :=
  pattern_stable B _ _ _ _ (fun _ => Or.inl rfl) (Or.inr rfl) (by simp)


variable (q : Pt J)

omit [DecidableEq G] [Fintype G] [∀ g, Fintype (L g)] in
theorem row_positive [Nonempty J] (hq : ∀ i, 0 < q i)
    (onto : ∀ g, Function.Surjective (B g).part) : ∀ v, 0 < facetRow B q v := by
  rintro (i|(_|⟨g,l,b⟩))
  · exact hq i
  · exact div_pos (Finset.sum_pos (fun i _ => hq i) Finset.univ_nonempty) (by norm_num)
  · obtain ⟨i, hi⟩ := onto g l
    apply div_pos _ (by norm_num : (0:ℝ) < 2)
    unfold partMass
    apply Finset.sum_pos'
    · intro j _
      split <;> [exact (hq j).le; exact le_rfl]
    · exact ⟨i, Finset.mem_univ _, by simp [hi, hq]⟩

theorem singleLit_tight (hbal : ∀ g l, residual (B g) q l = 0)
    (g : G) (l : L g) (b : Bool) :
    score (facetRow B q) (singleLit B g l b) = ∑ i, q i := by
  rw [score_singleLit]
  simp only [facetRow, balanced_credit B q hbal, sub_add_cancel]

theorem decline_tight (g : G) (s : L g → Bool) :
    score (facetRow B q) (pattern g s (fun _ => 0) 1) = ∑ i, q i := by
  rw [score_pattern]
  simp only [facetRow, mul_zero, Finset.sum_const_zero, zero_add, mul_one,
    div_eq_mul_inv, ← Finset.sum_mul, total_mass]
  ring

omit [DecidableEq G] [Fintype G] [∀ g, Fintype (L g)] in
theorem blocked_scale {p : Pt J} {t : ℝ} (ht : ∀ i, p i = t * q i)
    (g : G) (l : L g) (b : Bool) :
    blockedMass B p g l b = t * blockedMass B q g l b := by
  simp only [blockedMass, ht, Finset.mul_sum, mul_ite, mul_zero]

variable [Nonempty G]

theorem facet_unique (hbal : ∀ g l, residual (B g) q l = 0)
    (ker : ∀ p : Pt J, (∀ g l, residual (B g) p l = 0) → ∃ t : ℝ, ∀ i, p i = t * q i)
    (w : Pt (Node J L)) (d : ℝ) (he : ∀ x ∈ stab (graph B),
      score (facetRow B q) x = ∑ i, q i → score w x = d) :
    ∃ t : ℝ, (∀ i, w i = t * facetRow B q i) ∧ d = t * ∑ i, q i := by
  let p := fun i => w (job i)
  have hp : (∑ i, p i) = d := by
    rw [← score_allJobs w]
    apply he _ (subset_convexHull ℝ _ (allJobs_stable B))
    rw [score_allJobs]
    rfl
  have hl (g : G) (l : L g) (b : Bool) : w (lit g l b) = blockedMass B p g l b := by
    have h := he _ (subset_convexHull ℝ _ (singleLit_stable B g l b))
      (singleLit_tight B q hbal g l b)
    rw [score_singleLit] at h
    unfold p at *
    linarith only [h, hp]
  have hy (g : G) (s : L g → Bool) : w marker + ∑ l, w (lit g l (s l)) = d := by
    have h := he _ (subset_convexHull ℝ _ (decline_stable B g s))
      (decline_tight B q g s)
    simpa only [score_pattern, mul_zero, Finset.sum_const_zero, zero_add, mul_one] using h
  have hres (g : G) (l : L g) : residual (B g) p l = 0 := by
    have h := hy g (fun j => if j = l then true else false)
    have h' := hy g (fun _ => false)
    have diff : ∑ j, (w (lit g j (if j = l then true else false)) - w (lit g j false)) =
        w (lit g l true) - w (lit g l false) := by
      rw [Fintype.sum_eq_single l]
      · simp
      · intro j hj
        simp [hj]
    rw [Finset.sum_sub_distrib, hl g l true, hl g l false] at diff
    have h₁ := blocked_eq B p g l true
    have h₂ := blocked_eq B p g l false
    norm_num [polarity] at h₁ h₂
    linarith only [h, h', diff, h₁, h₂]
  obtain ⟨t, ht⟩ := ker p hres
  have hd : d = t * ∑ i, q i := by rw [← hp]; simp only [ht, Finset.mul_sum]
  have hlt (g : G) (l : L g) (b : Bool) :
      w (lit g l b) = t * (partMass B q g l / 2) := by
    rw [hl, blocked_scale B q ht, balanced_credit B q hbal]
  refine ⟨t, ?_, hd⟩
  rintro (i|(_|⟨g,l,b⟩))
  · exact ht i
  · have hh := hy (Classical.arbitrary G) (fun _ => false)
    simp only [hlt, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul, total_mass] at hh
    change w marker = t * ((∑ i, q i)/2)
    linarith only [hd, hh]
  · exact hlt g l b

omit [DecidableEq G] in
theorem fullFacet [Nonempty J] (hq : ∀ i, 0 < q i)
    (hbal : ∀ g l, residual (B g) q l = 0)
    (onto : ∀ g, Function.Surjective (B g).part)
    (ker : ∀ p : Pt J, (∀ g l, residual (B g) p l = 0) → ∃ t : ℝ, ∀ i, p i = t * q i) :
    FullFacet (graph B) (facetRow B q) (∑ i, q i) := by
  classical
  refine ⟨row_positive B q hq onto, Finset.sum_pos (fun i _ => hq i) Finset.univ_nonempty,
    fun _ hx => valid B q hq hbal hx, ?_, stab_full_dim _, facet_unique B q hbal ker⟩
  refine ⟨_, subset_convexHull ℝ _ (allJobs_stable B), ?_⟩
  exact score_allJobs (facetRow B q)

end Dense
end RankLab

