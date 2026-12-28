module
public import RankLab.DeletionsPatterns
public import RankLab.DeletionsPrices
public import RankLab.DeletionsSeparation

/-! Proper projections of the dense segment. -/
@[expose] public section
noncomputable section
namespace RankLab.Dense
open Patterns

variable {J G : Type} {L : G → Type} [Fintype J] [Nonempty J]
  [Fintype G] [Nonempty G] [DecidableEq G]
  [∀ g, Fintype (L g)] [∀ g, DecidableEq (L g)]
  (B : ∀ g, Partition J (L g))

omit [Nonempty J] in
theorem support_surplus {r : Pt (Node J L)} {H : ℝ}
    (hs : ∀ z ∈ stableIncidence (graph B), score r z ≤ H) :
    surplus B (jobs r) ≤ H - baseline (jobs r) (lights r) (r marker) := by
  apply support_gap
  · intro g s
    rw [← act_score]
    exact hs _ (act_stable B g s)
  · intro g s
    rw [← pass_score]
    exact hs _ (pass_stable B g s)

/-- If any coefficient vanishes then some job price is bounded by the total
unused score among the four choices per group. -/
theorem missing_price (q : J → ℝ) (hq : ∀ i, 0 < q i)
    (hsur : ∀ g, Function.Surjective (B g).part)
    (hbal : ∀ g l, residual (B g) q l = 0)
    {r : Pt (Node J L)} {H : ℝ}
    (hs : ∀ z ∈ stableIncidence (graph B), score r z ≤ H) (hz : ∃ i, r i = 0) :
    ∃ i, jobs r i ≤ 4*(Fintype.card G:ℝ) *
      (H - baseline (jobs r) (lights r) (r marker)) := by
  obtain ⟨i|(_|⟨g,l,b⟩), hi⟩ := hz
  · refine ⟨i, ?_⟩
    have hh := support_surplus B hs
    have hp : 0 ≤ surplus B (jobs r) := by
      unfold surplus
      positivity
    exact (show jobs r i = 0 from hi).le.trans
      (mul_nonneg (by positivity) (hp.trans hh))
  · let i : J := Classical.arbitrary J
    let g : G := Classical.arbitrary G
    exact ⟨i, gain_bound B hs g ((B g).sign i) i (Or.inr (pass_replace B hs g hi i))⟩
  · obtain ⟨i,hp,hb⟩ := balanced_blocker B q hq hsur hbal g l b
    exact ⟨i, gain_bound B hs g b i (Or.inl (act_replace B hs g l b hi i hp hb))⟩

/-- The same segment is feasible in all proper induced hulls simultaneously. -/
theorem deletions (m : ℕ) (hm : 100 ≤ m) (hc : Fintype.card G ≤ 131)
    (hj : Fintype.card J ≤ 192*m) (hsur : ∀ g, Function.Surjective (B g).part)
    (q : J → ℝ) (hq : ∀ i, 1/(2:ℝ)^m ≤ q i ∧ q i ≤ 1)
    (hbal : ∀ g l, residual (B g) q l = 0)
    (hstab : ∀ p : Pt J, ∃ t : ℝ, (∑ i, |p i - t*q i|)/1572 ≤ surplus B p)
    (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1/(2:ℝ)^(2*m))
    (S : Set (Node J L)) (hS : S ≠ Set.univ) :
    ∃ z ∈ ih (qstab (graph B)), ∀ i ∈ S, z i = point J L d i := by
  by_contra hx
  obtain ⟨r,H,hz,hs,hl⟩ := extend_support hS hx
  change ∀ z ∈ stableIncidence (graph B), score r z ≤ H at hs
  change H < score r (point J L d) at hl
  rw [score_baseline] at hl
  have hgap := support_surplus B hs
  obtain ⟨t,ht⟩ := hstab (jobs r)
  have hg : H - baseline (jobs r) (lights r) (r marker) < (∑ i, jobs r i)*d := by
    linarith only [hl]
  have hq0 : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (by positivity) (hq i).1
  obtain ⟨i,hi⟩ := missing_price B q hq0 hsur hbal hs hz
  have hhigh := prices_high m hm hj (jobs r) q hq hd hu ((ht.trans hgap).trans_lt hg) i
  have hp : 0 ≤ surplus B (jobs r) := by unfold surplus; positivity
  have hc' : 4 * (Fintype.card G:ℝ) ≤ 524 := by
    exact_mod_cast (show 4 * Fintype.card G ≤ 524 by omega)
  exact hhigh.not_ge (hi.trans (mul_le_mul hc' hg.le (hp.trans hgap) (by norm_num)))

end RankLab.Dense
