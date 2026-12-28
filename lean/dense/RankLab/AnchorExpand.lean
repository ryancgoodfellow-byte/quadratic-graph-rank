module
public import RankLab.AnchorCount

/-! A union bound over small sets and collections of internal arrows. -/
@[expose] public section
noncomputable section

namespace RankLab.Anchor

open Finset

variable {n : ℕ}

def arrows (S : Finset (Fin n)) : Finset (Arrow n) := univ ×ˢ S

@[simp] theorem card_arrows (S : Finset (Fin n)) : #(arrows S) = 32 * #S := by
  simp [arrows]

def bad (n s : ℕ) : Finset (Draw n) :=
  ((univ : Finset (Fin n)).powersetCard s).biUnion fun S =>
    ((arrows S).powersetCard (31*s)).biUnion (event S)

theorem unions {α β : Type} [DecidableEq β] (I : Finset α) (A : α → Finset β)
    (f : α → ℝ) (h : ∀ i ∈ I, (#(A i) : ℝ) ≤ f i) :
    (#(I.biUnion A) : ℝ) ≤ ∑ i ∈ I, f i := by
  exact le_trans (show (#(I.biUnion A) : ℝ) ≤ ∑ i ∈ I, (#(A i) : ℝ) by
    exact_mod_cast (card_biUnion_le (s := I) (t := A))) (sum_le_sum h)

theorem unions_const {α β : Type} [DecidableEq β] (I : Finset α) (A : α → Finset β)
    (r : ℝ) (h : ∀ i ∈ I, (#(A i) : ℝ) ≤ r) :
    (#(I.biUnion A) : ℝ) ≤ (#I : ℝ) * r := by
  simpa using unions I A (fun _ => r) h

theorem bad_bound (s : ℕ) (hs : 0 < s) (hn : 2*s ≤ n) :
    (#(bad n s) : ℝ) ≤ (Fintype.card (Draw n) : ℝ) * (1 / 2 : ℝ)^s := by
  let d : ℝ := Fintype.card (Draw n)
  let r : ℝ := d * ((s : ℝ) / n) ^ (31*s)
  unfold bad
  refine le_trans (unions_const _ _ (((32*s).choose (31*s) : ℝ) * r) ?_) ?_
  · intro S hS
    have hcard := (mem_powersetCard.mp hS).2
    refine le_trans (unions_const _ _ r ?_) ?_
    · intro T hT
      have ht := (mem_powersetCard.mp hT).2
      simpa only [hcard, ht] using event_bound (show 0 < n by omega) S T
    · rw [card_powersetCard, card_arrows, hcard]
  · rw [card_powersetCard, card_univ, Fintype.card_fin]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (failure_factor s hs hn) (by positivity))
    unfold r d
    exact le_of_eq (by ring)

def outgoing (p : Draw n) (S : Finset (Fin n)) : Finset (Arrow n) :=
  (arrows S).filter fun a => p a.1 a.2 ∉ S

def Expands (p : Draw n) : Prop :=
  ∀ S : Finset (Fin n), 2 * #S ≤ n → #S ≤ #(outgoing p S)

theorem mem_bad {p : Draw n} {S : Finset (Fin n)} (h : #(outgoing p S) < #S) :
    p ∈ bad n #S := by
  let T := (arrows S).filter fun a => p a.1 a.2 ∈ S
  have hs : #T + #(outgoing p S) = 32 * #S :=
    (card_filter_add_card_filter_not (s := arrows S) (fun a => p a.1 a.2 ∈ S)).trans
      (card_arrows S)
  obtain ⟨U, hU, hc⟩ := exists_subset_card_eq (show 31 * #S ≤ #T by omega)
  exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, mem_biUnion.mpr
    ⟨U, mem_powersetCard.mpr ⟨hU.trans (filter_subset _ _), hc⟩,
     mem_event.mpr fun a ha => (mem_filter.mp (hU ha)).2⟩⟩

theorem expands_exists (n : ℕ) : ∃ p : Draw n, Expands p := by
  let B := (Ico 1 (n/2+1)).biUnion (bad n)
  have hb : (#B : ℝ) < (Fintype.card (Draw n) : ℝ) := by
    refine lt_of_le_of_lt (unions _ (bad n)
      (fun s => (Fintype.card (Draw n) : ℝ) * (1/2 : ℝ)^s) ?_) ?_
    · intro s hs
      obtain ⟨hl, hu⟩ := mem_Ico.mp hs
      exact bad_bound s hl (by omega)
    · rw [← mul_sum]
      have hs : ∑ s ∈ Ico 1 (n/2+1), (1 / 2 : ℝ)^s < 1 := by
        rw [geom_sum_Ico' (by norm_num) (by omega)]
        rw [div_lt_iff₀ (by norm_num)]
        linarith [show 0 < (1/2 : ℝ)^(n/2+1) by positivity]
      exact mul_lt_of_lt_one_right (by positivity) hs
  by_contra! h
  have hu : univ ⊆ B := by
    intro p _
    have hn := h p
    unfold Expands at hn
    push Not at hn
    obtain ⟨S,hs,hc⟩ := hn
    exact mem_biUnion.mpr ⟨#S, mem_Ico.mpr ⟨by omega, by omega⟩, mem_bad hc⟩
  exact (not_le.mpr hb) (by exact_mod_cast (card_univ (α := Draw n) ▸ card_le_card hu :
    Fintype.card (Draw n) ≤ #B))

end RankLab.Anchor
