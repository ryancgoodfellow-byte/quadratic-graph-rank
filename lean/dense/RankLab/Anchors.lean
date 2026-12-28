module
public import RankLab.AnchorCoarea

/-! Split each permutation into three matchings, discarding loops. -/
@[expose] public section
noncomputable section
namespace RankLab

open Finset

namespace Anchor

variable {n : ℕ}

theorem color_partial (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    ∃ c : Fin n → Fin 3, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → σ i = j → c i ≠ c j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c, hc⟩ := ih
    have hlt : #({c (σ a), c (σ.symm a)} : Finset (Fin 3)) < #(univ : Finset (Fin 3)) := by
      exact lt_of_le_of_lt card_le_two (by simp)
    obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton, not_or] at hk
    refine ⟨Function.update c a k, ?_⟩
    intro i hi j hj hne he
    rcases mem_insert.mp hi with rfl | hi
    · subst j
      rw [Function.update_self, Function.update_of_ne hne.symm]
      exact hk.1
    rcases mem_insert.mp hj with rfl | hj
    · rw [Function.update_self, Function.update_of_ne hne]
      simpa only [← he, Equiv.symm_apply_apply] using Ne.symm hk.2
    · have hia : i ≠ a := fun h => ha (h ▸ hi)
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      rw [Function.update_of_ne hia, Function.update_of_ne hja]
      exact hc i hi j hj hne he

def Matching (E : Finset (Fin n × Fin n)) : Prop :=
  (∀ x ∈ E, x.1 ≠ x.2) ∧
  (∀ x ∈ E, ∀ y ∈ E, x ≠ y → x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2)

def weight (b : Fin n → ℝ) (E : Finset (Fin n × Fin n)) : ℝ :=
  ∑ x ∈ E, |b x.1 - b x.2|

theorem split_perm (σ : Equiv.Perm (Fin n)) :
    ∃ e : Fin 3 → Finset (Fin n × Fin n), (∀ k, Matching (e k)) ∧
      ∀ b : Fin n → ℝ, (∑ k, weight b (e k)) = ∑ i, |b i - b (σ i)| := by
  obtain ⟨c,hc⟩ := color_partial σ univ
  let S := univ.filter fun i => i ≠ σ i
  let f := fun i => (i, σ i)
  refine ⟨fun k => (S.filter (fun i => c i = k)).image f, ?_, ?_⟩
  · intro k
    constructor
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp (mem_filter.mp hi).1).2
    · intro x hx y hy hne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      have hn : i ≠ j := fun h => hne (congrArg f h)
      have h : c i = c j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      exact ⟨hn, fun hij => hc j (mem_univ _) i (mem_univ _) hn.symm hij.symm h.symm,
        fun hij => hc i (mem_univ _) j (mem_univ _) hn hij h, σ.injective.ne hn⟩
  · intro b
    have hf : Function.Injective f := fun _ _ he => congrArg Prod.fst he
    calc
      _ = ∑ k, ∑ i ∈ S with c i = k, |b i - b (σ i)| := by
        refine sum_congr rfl fun k _ => ?_
        rw [weight, sum_image hf.injOn]
      _ = ∑ i ∈ S, |b i - b (σ i)| := sum_fiberwise S c _
      _ = _ := by
        refine sum_subset (filter_subset _ _) ?_
        intro i hi h
        have he : i = σ i := by simpa [S] using h
        rw [← he, sub_self, abs_zero]

abbrev Slots := (Fin 32 × Fin 3) ⊕ Fin 31

theorem split_draw (p : Draw n) :
    ∃ e : Fin 127 → Finset (Fin n × Fin n), (∀ g, Matching (e g)) ∧
      ∀ b : Fin n → ℝ, (∑ g, weight b (e g)) = ∑ g, ∑ i, |b i - b (p g i)| := by
  choose E hm he using fun g => split_perm (p g)
  let F : Slots → Finset (Fin n × Fin n) :=
    Sum.elim (fun z => E z.1 z.2) (fun _ => ∅)
  let u : Fin 127 ≃ Slots := Fintype.equivOfCardEq (by simp [Slots])
  refine ⟨fun g => F (u g), ?_, ?_⟩
  · intro g
    change Matching (F (u g))
    cases u g with
    | inl z => exact hm z.1 z.2
    | inr _ => simp [F, Matching]
  · intro b
    calc
      _ = ∑ z, weight b (F z) := Equiv.sum_comp u (fun z => weight b (F z))
      _ = ∑ g, ∑ k, weight b (E g k) := by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp [F, weight]
      _ = _ := sum_congr rfl fun g _ => he g b

end Anchor

/-- Up to 127 loopless matchings controlling deviations from a common scalar. -/
theorem anchors_exist (n : ℕ) (hn : 2 ≤ n) :
    ∃ e : Fin 127 → Finset (Fin n × Fin n),
      (∀ g, ∀ x ∈ e g, x.1 ≠ x.2) ∧
      (∀ g, ∀ x ∈ e g, ∀ y ∈ e g, x ≠ y →
        x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2) ∧
      (∀ b : Fin n → ℝ, ∃ τ : ℝ, (∑ i, |b i - τ|) ≤ ∑ g, ∑ x ∈ e g, |b x.1 - b x.2|) := by
  obtain ⟨p,hp⟩ := Anchor.expands_exists n
  obtain ⟨e,hm,he⟩ := Anchor.split_draw p
  refine ⟨e, fun g => (hm g).1, fun g => (hm g).2, fun b => ?_⟩
  obtain ⟨t, ht⟩ := Anchor.comparison (by omega) p hp b
  exact ⟨t, ht.trans_eq (he b).symm⟩

end RankLab
