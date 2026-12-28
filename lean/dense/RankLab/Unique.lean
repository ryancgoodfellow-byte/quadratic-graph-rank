module
public import RankLab.DeletionsPatterns

/-! Any vertex other than the marker can be avoided by an induced five-cycle. -/
@[expose] public section
noncomputable section
namespace RankLab.Dense
open Patterns

private theorem no_exact_five {V : Type} (Γ : SimpleGraph V) (a b c d e z : V)
    (hab : Γ.Adj a b) (hbc : Γ.Adj b c) (hcd : Γ.Adj c d)
    (hde : Γ.Adj d e) (hea : Γ.Adj e a)
    (hac : a ≠ c ∧ ¬Γ.Adj a c) (had : a ≠ d ∧ ¬Γ.Adj a d)
    (hbd : b ≠ d ∧ ¬Γ.Adj b d) (hbe : b ≠ e ∧ ¬Γ.Adj b e)
    (hce : c ≠ e ∧ ¬Γ.Adj c e)
    (ha : z ≠ a) (hb : z ≠ b) (hc : z ≠ c) (hd : z ≠ d) (he : z ≠ e) :
    ¬ vertexExact Γ z := by
  classical
  let u : V → V → ℝ := fun v i => if i = v then 1/2 else 0
  let x : Pt V := fun i => u a i + u b i + u c i + u d i + u e i
  have hu (v i : V) : 0 ≤ u v i := by unfold u; split <;> norm_num
  have hx : x ∈ qstab Γ := by
    constructor
    · intro i
      unfold x
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hu _ _) (hu _ _)) (hu _ _))
        (hu _ _)) (hu _ _)
    intro C hC
    let t : V → ℝ := fun i => if i ∈ C then 1/2 else 0
    have hsum (v : V) : (∑ i ∈ C, u v i) = t v := by simp [u, t]
    have hpair {i j} (h : i ≠ j ∧ ¬Γ.Adj i j) : t i + t j ≤ 1/2 := by
      by_cases hi : i ∈ C
      · have hj : j ∉ C := fun hj => h.2 (hC hi hj h.1)
        simp [t, hi, hj]
      · by_cases hj : j ∈ C <;> norm_num [t, hi, hj]
    simp only [x, Finset.sum_add_distrib, hsum]
    by_cases h : a ∈ C
    · have ht : t a = 1/2 := by simp [t, h]
      linarith only [ht, hpair hac, hpair had, hpair hbe]
    · have ht : t a = 0 := by simp [t, h]
      linarith only [ht, hpair hbd, hpair hce]
  let f : Pt V → ℝ := fun w => w a + w b + w c + w d + w e
  have hf : IsLinearMap ℝ f := by
    constructor
    · intro w w'
      simp [f]
      ring
    · intro r w
      simp [f, mul_add]
  have valid (w : Pt V) (hw : w ∈ stableIncidence Γ) : f w ≤ 2 := by
    have hp {i j} (h : Γ.Adj i j) : w i + w j ≤ 1 := by
      rcases hw.1 i with hi|hi <;> rcases hw.1 j with hj|hj
      · norm_num [hi,hj]
      · norm_num [hi,hj]
      · norm_num [hi,hj]
      · exact (hw.2 hi hj h.ne h).elim
    unfold f
    rcases hw.1 a with hw'|hw'
    · linarith only [hw', hp hbc, hp hde]
    · linarith only [hw', hp hab, hp hea, hp hcd]
  intro h
  have hs : x ∈ stab Γ := by
    unfold vertexExact at h
    rw [← h]
    exact subset_convexHull ℝ _ ⟨hx, Or.inl (by simp [x, u, ha,hb,hc,hd,he])⟩
  have hbnd : f x ≤ 2 := convexHull_min (fun w hw => valid w hw) (convex_halfSpace_le hf 2) hs
  have hge (i : V) (hi : i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e) : 1/2 ≤ x i := by
    have ht : u i i = 1/2 := by simp [u]
    unfold x
    have hu₁ := hu a i
    have hu₂ := hu b i
    have hu₃ := hu c i
    have hu₄ := hu d i
    have hu₅ := hu e i
    rcases hi with h|h|h|h|h <;> subst i <;>
      linarith only [hu₁, hu₂, hu₃, hu₄, hu₅, ht]
  unfold f at hbnd
  linarith only [hbnd, hge a (by simp), hge b (by simp), hge c (by simp),
    hge d (by simp), hge e (by simp)]


variable {J G : Type} {L : G → Type} (B : ∀ g, Partition J (L g))

private theorem no_exact_pair (z : Node J L) (g : G) (i j : J)
    (hp : (B g).part j = (B g).part i) (hs : (B g).sign i ≠ (B g).sign j)
    (hz : z ≠ marker) (hi : z ≠ job i) (hj : z ≠ job j)
    (hl : ∀ l b, z ≠ lit g l b) : ¬ vertexExact (graph B) z := by
  let l := (B g).part i
  let b := (B g).sign i
  let c := (B g).sign j
  apply no_exact_five (graph B) marker (job i) (lit g l c) (lit g l b) (job j) z
  · trivial
  · exact (adj_job_lit B i g l c).mpr ⟨rfl, hs⟩
  · exact (adj_lit B g l l c b).mpr ⟨rfl,hs.symm⟩
  · exact ((adj_job_lit B j g l b).mpr ⟨hp,hs.symm⟩).symm
  · trivial
  · exact ⟨by simp [marker,lit], id⟩
  · exact ⟨by simp [marker,lit], id⟩
  · exact ⟨by simp [job,lit], fun h => ((adj_job_lit B i g l b).mp h).2 rfl⟩
  · have ne : i ≠ j := fun h => hs (congrArg (B g).sign h)
    exact ⟨by simp [job,ne], id⟩
  · exact ⟨by simp [lit,job], fun h => ((adj_job_lit B j g l c).mp h.symm).2 rfl⟩
  · exact hz
  · exact hi
  · exact hl _ _
  · exact hl _ _
  · exact hj

variable [Fintype J] [∀ g, DecidableEq (L g)] [∀ g, Fintype (L g)] (q : J → ℝ)

/-- Both signs in every group carry half the total mass. In particular an
excluded job of weight at most one cannot exhaust its sign class. -/
private theorem avoid_job (hu : ∀ i, q i ≤ 1) (ht : 2 < ∑ i, q i)
    (hbal : ∀ g l, residual (B g) q l = 0) (g : G) (j : J) :
    ∃ i, i ≠ j ∧ (B g).sign i = (B g).sign j := by
  have h := blocked_sum B q g (fun _ => 1) (!((B g).sign j))
  simp only [balanced_credit B q hbal, mul_one, div_eq_mul_inv, ← Finset.sum_mul,
    total_mass] at h
  by_contra! he
  rw [eq_comm, Fintype.sum_eq_single j] at h
  · simp at h
    linarith only [ht, h, hu j]
  · intro i hi
    simp [he i hi]

theorem unique_marker [Nonempty J] [Fintype G] (hg : 2 ≤ Fintype.card G)
    (hq : ∀ i, 0 < q i) (hu : ∀ i, q i ≤ 1) (ht : 2 < ∑ i, q i)
    (hbal : ∀ g l, residual (B g) q l = 0)
    (onto : ∀ g, Function.Surjective (B g).part) :
    ∀ z, z ≠ marker → ¬ vertexExact (graph B) z := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hg
  rintro (j|(_|⟨k,l,b⟩)) hz
  · let g := Classical.arbitrary G
    obtain ⟨i, hi, hs⟩ := avoid_job B q hu ht hbal g j
    obtain ⟨u, hp, he⟩ := balanced_blocker B q hq onto hbal g ((B g).part i) ((B g).sign i)
    have hj : j ≠ u := fun h => he ((congrArg (B g).sign h.symm).trans hs.symm)
    exact no_exact_pair B _ g i u hp he.symm hz
      (by simp [job, hi.symm]) (by simp [job, hj]) (by simp [lit])
  · exact (hz rfl).elim
  · obtain ⟨g,hg⟩ := exists_ne k
    let i := Classical.arbitrary J
    obtain ⟨u, hp, he⟩ := balanced_blocker B q hq onto hbal g ((B g).part i) ((B g).sign i)
    exact no_exact_pair B _ g i u hp he.symm hz
      (by simp [job]) (by simp [job]) (by simp [lit, hg.symm])

end RankLab.Dense

