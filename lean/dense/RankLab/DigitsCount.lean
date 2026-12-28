module
public import Mathlib

/-! A finite simultaneous count. We test every base-four digit of every multiple,
including the low digits. Taking the sum over the entire interval containing the
multiples loses a factor of the multiplier, which the extra trials absorb. -/
@[expose] public section
noncomputable section
namespace RankLab.Dyadic
open Finset

theorem chunks (a b : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ range (a*b), f x = ∑ q ∈ range a, ∑ r ∈ range b, f (b*q + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih, mul_comm b a]

/-- Failure of the two bits in positions 2k and 2k+1 to differ. -/
def miss (D k : ℕ) : ℕ :=
  if D / 4^k % 4 = 0 ∨ D / 4^k % 4 = 3 then 1 else 0

def weight (l D : ℕ) : ℕ := 16 ^ (∑ k ∈ range l, miss D k)

theorem weight_step (l q r : ℕ) (hr : r < 4) :
    weight (l+1) (4*q + r) = weight l q * 16 ^ miss r 0 := by
  have h : ∀ k, miss (4*q + r) (k+1) = miss q k := by
    intro k
    unfold miss
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide : 0 < 4),
      Nat.div_eq_of_lt hr, add_zero]
  have h0 : miss (4*q + r) 0 = miss r 0 := by simp [miss]
  unfold weight
  rw [sum_range_succ', pow_add, h0]
  simp_rw [h]

theorem weight_sum (l t : ℕ) : ∑ D ∈ range (t*4^l), weight l D = t * 34^l := by
  induction l with
  | zero => simp [weight]
  | succ l ih =>
    rw [pow_succ, ← mul_assoc, chunks]
    have h (q : ℕ) : ∑ r ∈ range 4, weight (l+1) (4*q+r) = weight l q * 34 := by
      trans ∑ r ∈ range 4, weight l q * 16 ^ miss r 0
      · exact sum_congr rfl fun r hr => weight_step l q r (mem_range.mp hr)
      rw [← mul_sum]
      congr 1
    simp_rw [h]
    rw [← sum_mul, ih, pow_succ, mul_assoc]

theorem weight_multiples (l t : ℕ) (ht : 0 < t) :
    ∑ D ∈ range (4^l), weight l (t*D) ≤ t * 34^l := by
  rw [← weight_sum]
  have hinj : Function.Injective (fun x : ℕ => t*x) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left ht h
  rw [← sum_image hinj.injOn]
  refine sum_le_sum_of_ne_zero ?_
  intro x hx _
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hd) ht)

def trials (m D : ℕ) : ℕ :=
  ∑ j ∈ range (2^(4*m)), weight (16*m) ((j+1)*D)

theorem trials_sum (m : ℕ) :
    ∑ D ∈ range (2^(32*m)), trials m D ≤ 2^(63*m)*2^(31*m) := by
  have h : 2 ^ (32*m) = (4:ℕ) ^ (16*m) := by
    rw [show 32*m = 2*(16*m) by ring, pow_mul]
    rfl
  unfold trials
  rw [sum_comm, h]
  calc
    _ ≤ ∑ _j ∈ range (2^(4*m)), 2^(4*m) * 34^(16*m) := by
      refine sum_le_sum fun j hj => (weight_multiples _ _ (Nat.succ_pos j)).trans ?_
      exact Nat.mul_le_mul_right _ (mem_range.mp hj)
    _ = (2^4 * (2^4 * 34^16))^m := by
      rw [sum_const, card_range, smul_eq_mul, pow_mul, pow_mul, mul_pow, mul_pow]
    _ ≤ (2^63*2^31)^m := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow, pow_mul, pow_mul]

/-- Count low residues on a whole number of periods. -/
def flag (b r D : ℕ) : ℕ := if D % b < r then 1 else 0

theorem flag_sum (a b r : ℕ) (hr : r ≤ b) :
    ∑ D ∈ range (a*b), flag b r D = a*r := by
  rw [chunks]
  have h (q : ℕ) : ∑ j ∈ range b, flag b r (b*q+j) = r := by
    trans ∑ j ∈ range b, if j < r then (1:ℕ) else 0
    · refine sum_congr rfl fun j hj => ?_
      rw [flag, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hj)]
    have hf : (range b).filter (· < r) = range r := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [sum_boole, hf, card_range, Nat.cast_id]
  simp only [h, sum_const, card_range, smul_eq_mul]

def shortfall (m k D : ℕ) : ℕ :=
  if m ≤ k then flag (2^k) (2^(k-m)) D else 0

theorem shortfall_sum (m k : ℕ) (hk : k ≤ 32*m) :
    ∑ D ∈ range (2^(32*m)), shortfall m k D ≤ 2^(31*m) := by
  by_cases h : m ≤ k
  · simp only [shortfall, h, ↓reduceIte]
    rw [show (2:ℕ)^(32*m) = 2^(32*m-k) * 2^k by rw [← pow_add, Nat.sub_add_cancel hk],
      flag_sum _ _ _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)), ← pow_add,
      show 32*m-k+(k-m) = 31*m by omega]
  · simp [shortfall, h]

def faults (m D : ℕ) : ℕ :=
  flag 2 1 D + ∑ j ∈ range (32*m), shortfall m (j+1) D

theorem faults_sum (m : ℕ) (hm : 100 ≤ m) :
    ∑ D ∈ range (2^(32*m)), faults m D ≤ 2^(32*m-1) + (32*m)*2^(31*m) := by
  unfold faults
  rw [sum_add_distrib, sum_comm (s := range (2^(32*m))) (t := range (32*m))]
  refine Nat.add_le_add ?_ ?_
  · rw [show (2:ℕ)^(32*m) = 2^(32*m-1) * 2 by rw [← pow_succ]; congr 1; omega,
      flag_sum _ _ _ (by decide), mul_one]
  · calc
      _ ≤ ∑ _j ∈ range (32*m), 2^(31*m) :=
        sum_le_sum fun j hj => shortfall_sum _ _ (mem_range.mp hj)
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]

theorem room (m : ℕ) (hm : 100 ≤ m) :
    (32*m+1)*2^(31*m) < 2^(32*m-1) := by
  have h : 32*m+1 < 2^(m-1) := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [show k+1-1 = k-1+1 by omega, pow_succ]
      omega
  rw [show (2:ℕ)^(32*m-1) = 2^(m-1)*2^(31*m) by rw [← pow_add]; congr 1; omega]
  exact Nat.mul_lt_mul_of_pos_right h (by positivity)

theorem total_bound (m : ℕ) (hm : 100 ≤ m) :
    ∑ D ∈ range (2^(32*m)), (2^(63*m)*faults m D + trials m D) <
      2^(32*m)*2^(63*m) := by
  rw [sum_add_distrib, ← mul_sum]
  apply lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ (faults_sum m hm)) (trials_sum m))
  have h := room m hm
  have hp : (2:ℕ)^(32*m) = 2^(32*m-1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  rw [← mul_add, mul_comm (2^(32*m)), hp]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  rw [add_mul, one_mul] at h
  omega

theorem choice (m : ℕ) (hm : 100 ≤ m) :
    ∃ D < 2^(32*m), faults m D = 0 ∧ trials m D < 2^(63*m) := by
  have ex : ∃ D ∈ range (2^(32*m)), 2^(63*m)*faults m D + trials m D < 2^(63*m) := by
    by_contra! h
    apply (total_bound m hm).not_ge
    calc
      _ = ∑ _D ∈ range (2^(32*m)), (2:ℕ)^(63*m) := by
        rw [sum_const, card_range, smul_eq_mul]
      _ ≤ _ := sum_le_sum h
  obtain ⟨D, hD, h⟩ := ex
  refine ⟨D, mem_range.mp hD, ?_, by omega⟩
  by_contra hf
  have : 2^(63*m) ≤ 2^(63*m)*faults m D := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hf)
  omega

theorem suffix_bound {m D k : ℕ} (hf : faults m D = 0) (hk : 1 ≤ k) (h : k ≤ 32*m) :
    2^k ≤ D % 2^k * 2^m := by
  unfold faults at hf
  by_cases he : m ≤ k
  · have hs : shortfall m k D ≤ ∑ j ∈ range (32*m), shortfall m (j+1) D := by
      simpa only [Nat.sub_add_cancel hk] using
        single_le_sum (f := fun j => shortfall m (j+1) D)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (show k-1 < 32*m by omega))
    have hr : 2^(k-m) ≤ D % 2^k := by
      by_contra! hb
      rw [show shortfall m k D = 1 by simp [shortfall, flag, he, hb]] at hs
      omega
    have hb := Nat.mul_le_mul_right (2^m) hr
    rwa [← pow_add, Nat.sub_add_cancel he] at hb
  · have ho : D % 2^k ≠ 0 := by
      intro hz
      have ho : D % 2 = 0 := by
        have hd : 2 ∣ 2^k := dvd_pow_self 2 (by omega : k ≠ 0)
        rw [← Nat.mod_mod_of_dvd D hd, hz, Nat.zero_mod]
      simp [flag, ho] at hf
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_ge he)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ho))

theorem misses_bound {m D t : ℕ} (ht : 1 ≤ t) (hu : t ≤ 2^(4*m))
    (h : trials m D < 2^(63*m)) :
    4 * (∑ k ∈ range (16*m), miss (t*D) k) < 63*m := by
  have hw : weight (16*m) (t*D) ≤ trials m D := by
    unfold trials
    simpa only [Nat.sub_add_cancel ht] using
      single_le_sum (f := fun j => weight (16*m) ((j+1)*D))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (show t-1 < 2^(4*m) by omega))
  by_contra! hbad
  apply h.not_ge
  apply le_trans _ hw
  unfold weight
  rw [show (16:ℕ) = 2^4 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hbad

end RankLab.Dyadic
