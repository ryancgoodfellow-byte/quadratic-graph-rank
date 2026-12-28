module
public import RankLab.Concrete

/-! A putative separation forces every signed job price to be large and positive.
We use the weaker exponential floor on the kernel coordinates. -/
@[expose] public section
noncomputable section
namespace RankLab.Dense
open Finset

theorem deletion_scale (m : ℕ) (hm : 100 ≤ m) :
    (2096:ℝ) * (192*m) + 1572 ≤ 2^m := by
  have h : 2096 * (192*m) + 1572 ≤ 2^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  exact_mod_cast h

theorem prices_high {J : Type} [Fintype J] (m : ℕ) (hm : 100 ≤ m)
    (hc : Fintype.card J ≤ 192*m) (p q : J → ℝ)
    (hq : ∀ i, 1/(2:ℝ)^m ≤ q i ∧ q i ≤ 1) {d t : ℝ} (hd : 0 ≤ d)
    (hu : d ≤ 1/(2:ℝ)^(2*m))
    (hr : (∑ i, |p i - t * q i|) / 1572 < (∑ i, p i)*d) (i : J) :
    524 * ((∑ i, p i)*d) < p i := by
  let T := ∑ i, p i
  let K := T*d
  let R := ∑ i, |p i - t*q i|
  let a := (2:ℝ)^m
  have hR : R < 1572*K := by
    change R/1572 < K at hr
    linarith
  have hK : 0 < K := by
    have hr0 : 0 ≤ R := sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hT : 0 < T := pos_of_mul_pos_left hK hd
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hK' : K * (a*a) ≤ T := by
    have hpow : (2:ℝ)^(2*m) = a*a := by rw [two_mul, pow_add]
    rw [hpow, le_div_iff₀ (by positivity)] at hu
    exact (mul_assoc T d _).le.trans ((mul_le_mul_of_nonneg_left hu hT.le).trans (mul_one T).le)
  have hi : |p i - t*q i| ≤ R :=
    single_le_sum (f := fun j => |p j - t*q j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  by_contra! hpi
  change p i ≤ 524*K at hpi
  have ht : t ≤ 2096*K*a := by
    by_contra! hn
    have ht' : 0 ≤ t := (show (0:ℝ) ≤ 2096*K*a by positivity).trans hn.le
    have hh : 2096*K < t * q i := calc
      _ < t/a := (lt_div_iff₀ ha').mpr hn
      _ = t * (1/a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hq i).1 ht'
    linarith only [hR, hi, hpi, hh, neg_le_abs (p i - t*q i)]
  have htq (j : J) : t*q j ≤ 2096*K*a := by
    have hq0 : 0 ≤ q j := le_trans (by positivity) (hq j).1
    exact (mul_le_mul_of_nonneg_right ht hq0).trans
      (mul_le_of_le_one_right (by positivity) (hq j).2)
  have hsum : T ≤ R + (192*m) * (2096*K*a) := by
    have hc' : (Fintype.card J:ℝ) ≤ 192*m := by exact_mod_cast hc
    calc
      T ≤ ∑ j, (|p j - t*q j| + 2096*K*a) := by
        exact sum_le_sum (fun j _ => by linarith only [htq j, le_abs_self (p j - t*q j)])
      _ = R + (Fintype.card J:ℝ) * (2096*K*a) := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' (by positivity))
  have hscale : 2096*(192*(m:ℝ))+1572 ≤ a := deletion_scale m hm
  linarith only [hR, hsum, hK', mul_le_mul_of_nonneg_right hscale (show 0 ≤ K*a by positivity),
    mul_le_mul_of_nonneg_left ha hK.le]

end RankLab.Dense
