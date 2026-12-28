module
public import RankLab.ConcreteFacet

/-! A replacement at a zero-priced coordinate and the four constant-sign choices. -/
@[expose] public section
noncomputable section
namespace RankLab.Dense
open Patterns Finset

variable {J G : Type} {L : G → Type} (B : ∀ g, Partition J (L g))
  [Fintype J] [Fintype G] [∀ g, Fintype (L g)]

def jobs (r : Pt (Node J L)) (i : J) : ℝ := r (job i)
def lights (r : Pt (Node J L)) (g : G) (l : L g) (b : Bool) : ℝ := r (lit g l b)

theorem score_baseline (r : Pt (Node J L)) (d : ℝ) :
    score r (point J L d) =
      baseline (jobs r) (lights r) (r marker) + (∑ i, jobs r i) * d := by
  unfold score
  rw [node_sum]
  simp only [jobs, lights, point, baseline, ← add_mul, ← sum_mul]
  ring

/-- When a missing vertex is the only possible obstacle, add the job. -/
theorem replace_bound {r x : Pt (Node J L)} {H : ℝ}
    (hs : ∀ z ∈ stableIncidence (graph B), score r z ≤ H)
    (hx : x ∈ stableIncidence (graph B)) (i : J) (v : Node J L)
    (hiv : job i ≠ v) (hi : x (job i) = 0) (hv : r v = 0)
    (hn : ∀ w, x w = 1 → (graph B).Adj (job i) w → w = v) :
    score r x + jobs r i ≤ H := by
  classical
  let z : Pt (Node J L) := fun w => if w = job i then 1 else if w = v then 0 else x w
  have h1 (w : Node J L) (hw : z w = 1) : w = job i ∨ (w ≠ v ∧ x w = 1) := by
    by_cases h : w = job i
    · exact Or.inl h
    · by_cases he : w = v
      · simp [z, he, hiv.symm] at hw
      · exact Or.inr ⟨he, by simpa [z,h,he] using hw⟩
  have hz : z ∈ stableIncidence (graph B) := by
    constructor
    · intro w
      unfold z
      split
      · exact Or.inr rfl
      split
      · exact Or.inl rfl
      exact hx.1 _
    · intro w hw u hu hwu e
      rcases h1 w hw with rfl | ⟨hw',hwx⟩ <;> rcases h1 u hu with rfl | ⟨hu',hux⟩
      · exact hwu rfl
      · exact hu' (hn _ hux e)
      · exact hw' (hn _ hwx e.symm)
      · exact hx.2 hwx hux hwu e
  have he (w : Node J L) :
      r w * z w = r w * x w + if w = job i then jobs r i else 0 := by
    by_cases hw : w = job i
    · subst w
      simp [z, hi, jobs]
    · by_cases hw' : w = v
      · subst w
        simp [hv, hw]
      · simp [z, hw, hw']
  have ht := hs z hz
  simpa only [score, he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] using ht

variable [DecidableEq G]

def act (g : G) (s : L g → Bool) : Pt (Node J L) :=
  pattern g s (available (B g) s) 0

def pass (J : Type) (g : G) (s : L g → Bool) : Pt (Node J L) :=
  pattern g s (fun _ => 0) 1

omit [Fintype J] [Fintype G] [∀ g, Fintype (L g)] in
theorem act_stable (g : G) (s : L g → Bool) : act B g s ∈ stableIncidence (graph B) := by
  apply pattern_stable B
  · intro i
    unfold available
    split <;> simp
  · exact Or.inl rfl
  · intro i hi
    exact ⟨rfl, by simpa [available] using hi⟩

omit [Fintype J] [Fintype G] [∀ g, Fintype (L g)] in
theorem pass_stable (g : G) (s : L g → Bool) : pass J g s ∈ stableIncidence (graph B) :=
  pattern_stable B g s _ _ (fun _ => Or.inl rfl) (Or.inr rfl) (by simp)

theorem act_score (r : Pt (Node J L)) (g : G) (s : L g → Bool) :
    score r (act B g s) = buy (B g) (jobs r) (lights r g) s := by
  rw [act, score_pattern]
  simp [buy, jobs, lights, mul_comm]

theorem pass_score (r : Pt (Node J L)) (g : G) (s : L g → Bool) :
    score r (pass J g s) = decline (lights r g) (r marker) s := by
  rw [pass, score_pattern]
  simp [decline, lights]

theorem act_replace {r : Pt (Node J L)} {H : ℝ}
    (hs : ∀ z ∈ stableIncidence (graph B), score r z ≤ H)
    (g : G) (l : L g) (b : Bool) (hz : r (lit g l b) = 0) (i : J)
    (hp : (B g).part i = l) (hb : (B g).sign i ≠ b) :
    score r (act B g (fun _ => b)) + jobs r i ≤ H := by
  apply replace_bound B hs (act_stable B g _) i (lit g l b) (by simp [job, lit]) _ hz
  · rintro (j|(_|⟨k,t,c⟩)) hw e
    · exact e.elim
    · exact (zero_ne_one hw).elim
    · by_cases h : k = g
      · subst k
        have hc : b = c := by simpa [act] using hw
        have ht : l = t := hp.symm.trans ((adj_job_lit B i g t c).mp e).1
        rw [← hc, ← ht]
      · exact (zero_ne_one ((pattern_other (fun _ => b) (available (B g) (fun _ => b))
          0 t c h).symm.trans hw)).elim
  · change available (B g) (fun _ => b) i = 0
    simp [available, hb.symm]

theorem pass_replace {r : Pt (Node J L)} {H : ℝ}
    (hs : ∀ z ∈ stableIncidence (graph B), score r z ≤ H)
    (g : G) (hz : r marker = 0) (i : J) :
    score r (pass J g (fun _ => (B g).sign i)) + jobs r i ≤ H := by
  apply replace_bound B hs (pass_stable B g _) i marker (by simp [job, marker]) rfl hz
  rintro (j|(_|⟨k,t,c⟩)) hw e
  · exact e.elim
  · rfl
  · by_cases h : k = g
    · subst k
      have hc : (B g).sign i = c := by simpa [pass] using hw
      exact (((adj_job_lit B i g t c).mp e).2 hc).elim
    · exact (zero_ne_one ((pattern_other (fun _ => (B g).sign i)
        (fun _ : J => (0:ℝ)) 1 t c h).symm.trans hw)).elim

/-- Total unused score among the four constant-sign choices in one group. -/
def slack (r : Pt (Node J L)) (H : ℝ) (g : G) : ℝ :=
  4*H - (score r (act B g (fun _ => true)) + score r (act B g (fun _ => false)) +
    score r (pass J g (fun _ => true)) + score r (pass J g (fun _ => false)))

theorem slack_eq (r : Pt (Node J L)) (H : ℝ) (g : G) :
    slack B r H g =
      4*H - ((∑ i, jobs r i) + 2*r marker +
        2*(∑ l, (lights r g l true + lights r g l false))) := by
  have hp : (∑ i, available (B g) (fun _ => true) i * jobs r i) +
      (∑ i, available (B g) (fun _ => false) i * jobs r i) = ∑ i, jobs r i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases h : (B g).sign i <;> simp [available, h]
  simp only [slack, act_score, pass_score, buy, decline, sum_add_distrib]
  linarith only [hp]

theorem slack_sum [Nonempty G] (r : Pt (Node J L)) (H : ℝ) :
    (∑ g, slack B r H g) =
      4*(Fintype.card G:ℝ) * (H - baseline (jobs r) (lights r) (r marker)) := by
  simp_rw [slack_eq]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, baseline]
  have hc : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp
  ring

theorem gain_bound [Nonempty G] {r : Pt (Node J L)} {H : ℝ}
    (hs : ∀ z ∈ stableIncidence (graph B), score r z ≤ H) (g : G) (b : Bool) (i : J)
    (hg : score r (act B g (fun _ => b)) + jobs r i ≤ H ∨
      score r (pass J g (fun _ => b)) + jobs r i ≤ H) :
    jobs r i ≤ 4*(Fintype.card G:ℝ) * (H - baseline (jobs r) (lights r) (r marker)) := by
  have h (k : G) (a : Bool) := hs _ (act_stable B k (fun _ => a))
  have h' (k : G) (a : Bool) := hs _ (pass_stable B k (fun _ => a))
  rw [← slack_sum B]
  have hn (k : G) : 0 ≤ slack B r H k := by
    unfold slack
    linarith only [h k true, h k false, h' k true, h' k false]
  apply le_trans _ (single_le_sum (fun k _ => hn k) (mem_univ g))
  unfold slack
  cases b <;> rcases hg with hg|hg <;>
    linarith only [hg, h g true, h g false, h' g true, h' g false]

omit [Fintype G] [∀ g, Fintype (L g)] [DecidableEq G] in
theorem balanced_blocker [∀ g, DecidableEq (L g)] (q : J → ℝ)
    (hq : ∀ i, 0 < q i) (hsur : ∀ k, Function.Surjective (B k).part)
    (hbal : ∀ k t, residual (B k) q t = 0) (g : G) (l : L g) (b : Bool) :
    ∃ i, (B g).part i = l ∧ (B g).sign i ≠ b := by
  obtain ⟨j, hj⟩ := hsur g l
  have hp : 0 < partMass B q g l := by
    refine sum_pos' ?_ ⟨j, mem_univ j, ?_⟩
    · intro i _
      split
      · exact (hq i).le
      · exact le_rfl
    · simpa [hj] using hq j
  by_contra! hno
  have hz : blockedMass B q g l b = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases he : (B g).part i = l
    · simp [he, hno i he]
    · simp [he]
  linarith only [balanced_credit B q hbal g l b, hz, hp]

end RankLab.Dense
