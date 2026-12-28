module
public import Mathlib

/-! Existence of 32 permutations with at least one outward arrow per
vertex of each small set, counted with multiplicity. -/
@[expose] public section
noncomputable section

namespace RankLab.Anchor

open Finset

variable {n : ℕ}

abbrev Draw (n : ℕ) := Fin 32 → Equiv.Perm (Fin n)
abbrev Arrow (n : ℕ) := Fin 32 × Fin n

def event (S : Finset (Fin n)) (T : Finset (Arrow n)) : Finset (Draw n) :=
  univ.filter fun p => ∀ a ∈ T, p a.1 a.2 ∈ S

@[simp] theorem mem_event {S : Finset (Fin n)} {T : Finset (Arrow n)} {p : Draw n} :
    p ∈ event S T ↔ ∀ a ∈ T, p a.1 a.2 ∈ S := by
  simp [event]

/-- Exchange the value of one specified arrow with a marked vertex.
The new mark remembers the previous value. -/
def flip (a : Arrow n) (z : Draw n × Fin n) : Draw n × Fin n :=
  (fun g => if g = a.1 then (z.1 g).trans (Equiv.swap (z.1 a.1 a.2) z.2) else z.1 g,
   z.1 a.1 a.2)

theorem flip_inv (a : Arrow n) : Function.Involutive (flip a) := by
  rintro ⟨p, v⟩
  apply Prod.ext
  · funext g
    apply Equiv.ext
    intro i
    by_cases hg : g = a.1
    · subst g
      simp [flip, Equiv.swap_comm v]
    · simp [flip, hg]
  · simp [flip]

theorem switch_bound (S : Finset (Fin n)) (T : Finset (Arrow n)) (a : Arrow n) (ha : a ∉ T) :
    #(event S (insert a T)) * n ≤ #(event S T) * #S := by
  suffices #(event S (insert a T) ×ˢ (univ : Finset (Fin n))) ≤ #(event S T ×ˢ S) by
    simpa using this
  refine card_le_card_of_injOn (flip a) ?_ (flip_inv a).injective.injOn
  rintro ⟨p,v⟩ h
  have hp := mem_event.mp (mem_product.mp h).1
  have hm := hp a (mem_insert_self a T)
  refine mem_product.mpr ⟨mem_event.mpr ?_, hm⟩
  rintro ⟨g,i⟩ hi
  have hgi : p g i ∈ S := hp (g,i) (mem_insert_of_mem hi)
  by_cases hg : g = a.1
  · subst g
    have hne : i ≠ a.2 := by
      intro heq
      subst i
      exact ha hi
    simp only [flip, ite_eq_left, Equiv.trans_apply]
    by_cases hv : p a.1 i = v
    · rw [hv, Equiv.swap_apply_right]
      exact hm
    · rw [Equiv.swap_apply_of_ne_of_ne ((p a.1).injective.ne hne) hv]
      exact hgi
  · simpa only [flip, ite_eq_right hg] using hgi

theorem event_bound (hn : 0 < n) (S : Finset (Fin n)) (T : Finset (Arrow n)) :
    (#(event S T) : ℝ) ≤ (Fintype.card (Draw n) : ℝ) * ((#S : ℝ) / n) ^ #T := by
  induction T using Finset.induction_on with
  | empty => simp [event]
  | @insert a T ha ih =>
    rw [card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast switch_bound S T a ha

theorem binom (s m : ℕ) (h : s ≤ m) :
    (m.choose s : ℝ) ≤ (3 / (s : ℝ) * m) ^ s := by
  refine le_trans ?_ ((Real.sum_choose_le_exp_pow h).trans ?_)
  · exact single_le_sum (f := fun i => (m.choose i : ℝ)) (fun i _ => by positivity)
      (mem_range_succ_iff.mpr (le_refl _))
  · gcongr
    exact Real.exp_one_lt_three.le

theorem failure_factor (s : ℕ) (hs : 0 < s) (hn : 2 * s ≤ n) :
    (n.choose s : ℝ) * ((32*s).choose (31*s) : ℝ) * ((s : ℝ) / n) ^ (31*s)
      ≤ (1 / 2 : ℝ) ^ s := by
  have hn' : 0 < n := by omega
  have hx : (s : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast hn
  rw [show (32*s).choose (31*s) = (32*s).choose s by
    simpa [show 32*s - s = 31*s by omega] using Nat.choose_symm (show s ≤ 32*s by omega)]
  calc
    _ ≤ (3 / (s : ℝ) * n) ^ s * (3 / (s : ℝ) * (32*s : ℕ)) ^ s *
          ((s : ℝ) / n) ^ (31*s) := by
      gcongr <;> apply binom <;> omega
    _ = (288 * ((s : ℝ) / n)^30) ^ s := by
      rw [pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      push_cast
      field_simp
      ring
    _ ≤ (288 * (1 / 2 : ℝ)^30) ^ s := by gcongr
    _ ≤ _ := by gcongr; norm_num

end RankLab.Anchor
