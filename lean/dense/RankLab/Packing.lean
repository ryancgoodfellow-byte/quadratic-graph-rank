module
public import RankLab.Bare
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators

/-! Packing disjoint signed equations into job partitions. -/
@[expose] public section
noncomputable section
namespace RankLab.Packing
open Patterns
variable {U K : Type} [Fintype U] [Fintype K]

abbrev Jobs (U : Type) := Bool × U
def twice (r : Pt U) : Pt (Jobs U) := fun j => r j.2
def blend (p : Pt (Jobs U)) : Pt U := fun i => p (true,i) + p (false,i)
def cost (F : K → Pt U) (x : Pt U) : ℝ := ∑ k, |∑ i, F k i * x i|

structure Group (U : Type) [Fintype U] (r : Pt U) where
  L : Type
  fin : Fintype L
  dec : DecidableEq L
  B : Partition (Jobs U) L
  onto : Function.Surjective B.part
  count : Fintype.card L ≤ Fintype.card U
  balanced : ∀ l, Patterns.residual B (twice r) l = 0

attribute [instance] Group.fin Group.dec
variable {r : Pt U}
def energy (g : Group U r) (p : Pt (Jobs U)) := ∑ l, |Patterns.residual g.B p l|

theorem copies (r : Pt U) [DecidableEq U] : ∃ g : Group U r, ∀ p,
    energy g p = ∑ i, |p (true,i) - p (false,i)| := by
  let B : Partition (Jobs U) U := ⟨Prod.snd, Prod.fst⟩
  have eq : ∀ p : Pt (Jobs U), ∀ l, Patterns.residual B p l = p (true,l) - p (false,l) := by
    intro p l
    simp [Patterns.residual, entry, B, polarity, Fintype.sum_prod_type,
      ite_mul, sub_eq_add_neg, add_comm]
  refine ⟨⟨U, inferInstance, inferInstance, B, fun i => ⟨(true,i),rfl⟩, le_rfl,
    fun l => by rw [eq]; exact sub_self _⟩, ?_⟩
  intro p
  exact Finset.sum_congr rfl fun i _ => congrArg abs (eq p i)

theorem pack (r : Pt U) (F : K → Pt U)
    (signed : ∀ k i, F k i ≠ 0 → F k i = 1 ∨ F k i = -1)
    (used : ∀ k, ∃ i, F k i ≠ 0)
    (unique : ∀ k l i, F k i ≠ 0 → F l i ≠ 0 → k = l)
    (ker : ∀ k, ∑ i, F k i * r i = 0) :
    ∃ g : Group U r, ∀ p, cost F (blend p) ≤ energy g p := by
  classical
  let free := fun i => ¬ ∃ k, F k i ≠ 0
  let L := K ⊕ {i // free i}
  let f : U → L := fun i => if h : ∃ k, F k i ≠ 0 then .inl h.choose else .inr ⟨i,h⟩
  have f₁ (k : K) (i : U) : f i = .inl k ↔ F k i ≠ 0 := by
    unfold f
    split
    · rename_i h
      rw [Sum.inl.injEq]
      exact ⟨fun e => e ▸ h.choose_spec, unique _ _ i h.choose_spec⟩
    · rename_i h
      exact iff_of_false (by simp) (fun hi => h ⟨k,hi⟩)
  have f₂ (l : {i // free i}) (i : U) : f i = .inr l ↔ i = l.val := by
    unfold f
    split
    · rename_i h
      exact iff_of_false (by simp) (fun hi => l.property (hi ▸ h))
    · rw [Sum.inr.injEq, Subtype.ext_iff]
  have surj : Function.Surjective f := by
    rintro (k|l)
    · obtain ⟨i,hi⟩ := used k
      exact ⟨i,(f₁ k i).mpr hi⟩
    · exact ⟨l.val,(f₂ l _).mpr rfl⟩
  let B : Partition (Jobs U) L := ⟨fun j => f j.2,
    fun j => match f j.2 with
    | .inl k => decide (F k j.2 = 1)
    | .inr _ => j.1⟩
  have ent (k : K) (b : Bool) (i : U) : entry B (.inl k) (b,i) = F k i := by
    by_cases hi : F k i ≠ 0
    · have h := (f₁ k i).mpr hi
      simp only [entry,B,h,ite_true]
      rcases signed k i hi with he|he <;> norm_num [polarity,he]
    · simp [entry,B, mt (f₁ k i).mp hi, not_ne_iff.mp hi]
  have eq (k : K) (p : Pt (Jobs U)) :
      Patterns.residual B p (.inl k) = ∑ i, F k i * blend p i := by
    simp [Patterns.residual, Fintype.sum_prod_type, ent, blend, mul_add,
      Finset.sum_add_distrib,add_comm]
  have bal : ∀ l, Patterns.residual B (twice r) l = 0 := by
    rintro (k|l)
    · rw [eq]
      simp [blend,twice,mul_add,Finset.sum_add_distrib,ker]
    · have e (b : Bool) (i : U) : entry B (.inr l) (b,i) =
          if i = l.val then polarity b else 0 := by
        by_cases h : i = l.val
        · subst i; simp [entry,B,(f₂ l l.val).mpr rfl]
        · simp [entry,B,mt (f₂ l i).mp h,h]
      simp [Patterns.residual,Fintype.sum_prod_type,e,twice,polarity,ite_mul]
  have onto : Function.Surjective B.part := by
    intro l
    obtain ⟨i,h⟩ := surj l
    exact ⟨(true,i),h⟩
  refine ⟨⟨L,inferInstance,inferInstance,B,onto,Fintype.card_le_of_surjective _ surj,bal⟩,?_⟩
  intro p
  change cost F (blend p) ≤ ∑ l : K ⊕ {i // free i}, |Patterns.residual B p l|
  rw [Fintype.sum_sum_type]
  simp only [eq,cost]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

end RankLab.Packing
