module
public import RankLab.DigitsCount

/-! Transfer the integer count directly to finite dyadic suffixes. -/
@[expose] public section
noncomputable section
namespace RankLab
namespace Dyadic
open Finset

def suffix (D k : ℕ) : ℝ := ((D % 2^k : ℕ) : ℝ) / (2:ℝ)^k

def digit (D k : ℕ) : Bool := decide (D / 2^k % 2 = 1)

theorem suffix_step (D k : ℕ) :
    2 * suffix D (k+1) = (if digit D k then (1:ℝ) else 0) + suffix D k := by
  have h : D % 2^k + 2^k * (D / 2^k % 2) = D % 2^(k+1) := by
    have hd := Nat.mod_add_div (D % (2^k * 2)) (2^k)
    rwa [Nat.mod_mod_of_dvd D (dvd_mul_right _ _), Nat.mod_mul_right_div_self,
      ← pow_succ] at hd
  have hb : (if digit D k then (1:ℝ) else 0) = ((D / 2^k % 2 : ℕ) : ℝ) := by
    have hl := Nat.mod_lt (D / 2^k) (by decide : 0 < 2)
    rcases (show D / 2^k % 2 = 0 ∨ D / 2^k % 2 = 1 by omega) with e|e <;>
      simp [digit, e]
  rw [hb]
  unfold suffix
  rw [← h]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem suffix_bounds {m D k : ℕ} (hf : faults m D = 0) (hk : 1 ≤ k) (h : k ≤ 32*m) :
    1/(2:ℝ)^m ≤ suffix D k ∧ suffix D k ≤ 1 := by
  unfold suffix
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast suffix_bound hf hk h
  · rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast (Nat.mod_lt D (show (0:ℕ) < 2^k by positivity)).le

theorem away (a b : ℕ) (hb : 0 < b)
    (h₁ : b ≤ a % (b*4)) (h₂ : a % (b*4) < 3*b) (z : ℤ) :
    (1:ℝ)/4 ≤ |(z:ℝ) - a / ((b:ℝ)*4)| := by
  let q := a / (b*4)
  have hh : a % (b*4) + b*4*q = a := Nat.mod_add_div _ _
  have hl : (q:ℝ) + 1/4 ≤ a / ((b:ℝ)*4) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (b:ℝ) + b*4*q := by ring
      _ ≤ _ := by exact_mod_cast (show b + b*4*q ≤ a by omega)
  have hu : (a:ℝ) / ((b:ℝ)*4) ≤ q + 3/4 := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (3:ℝ)*b+b*4*q := by exact_mod_cast (show a ≤ 3*b+b*4*q by omega)
      _ = _ := by ring
  rcases le_or_gt z (q:ℤ) with hz | hz
  · have hz' : (z:ℝ) ≤ q := by exact_mod_cast hz
    exact le_trans (by linarith) (neg_le_abs _)
  · have hz' : (q:ℝ) + 1 ≤ z := by exact_mod_cast (show (q:ℤ) + 1 ≤ z by omega)
    exact le_trans (by linarith) (le_abs_self _)

theorem trial_lower (t D k : ℕ) (z : ℤ) :
    (1:ℝ) ≤ 4 * |(z:ℝ) - t * suffix D (2*k+2)| + miss (t*D) k := by
  unfold miss
  split
  · push_cast
    exact le_add_of_nonneg_left (by positivity)
  next h =>
    let b := 4^k
    let a := t * (D % (b*4))
    have hb : 0 < b := by unfold b; positivity
    have eq : a % (b*4) / b = t*D / 4^k % 4 := by
      unfold a
      rw [Nat.mul_mod_mod, Nat.mod_mul_right_div_self]
    have h₄ := Nat.mod_lt (t*D / 4^k) (by decide : 0 < 4)
    have h₁ : b ≤ a % (b*4) := by
      by_contra! hn
      rw [Nat.div_eq_of_lt hn] at eq
      omega
    have h₂ : a % (b*4) < 3*b := (Nat.div_lt_iff_lt_mul hb).mp (by omega)
    have hs : (t:ℝ) * suffix D (2*k+2) = (a:ℝ) / ((b:ℝ)*4) := by
      have e : (2:ℕ)^(2*k+2) = b*4 := by rw [pow_add, pow_mul]; rfl
      unfold suffix a
      rw [e, ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, e]
      push_cast
      ring
    rw [hs, Nat.cast_zero, add_zero]
    linarith [away a b hb h₁ h₂ z]

theorem spread {m D t : ℕ} (ht : 1 ≤ t) (hu : t ≤ 2^(4*m))
    (h : trials m D < 2^(63*m)) (z : Fin (32*m) → ℤ) :
    (32*(m:ℝ))/1024 ≤ ∑ i, |(z i:ℝ) - t * suffix D (32*m-i.val)| := by
  let e : Fin (16*m) → Fin (32*m) := fun k => ⟨32*m - (2*k.val+2), by omega⟩
  have he : Function.Injective e := by
    intro i j hij
    have : 32*m - (2*i.val+2) = 32*m - (2*j.val+2) := congrArg Fin.val hij
    exact Fin.ext (by omega)
  let err : Fin (32*m) → ℝ := fun i => |(z i:ℝ) - t * suffix D (32*m-i.val)|
  have herr : ∑ k, err (e k) ≤ ∑ i, err i := by
    rw [← sum_image he.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  have hl : ∀ k : Fin (16*m), (1:ℝ) ≤ 4 * err (e k) + miss (t*D) k.val := by
    intro k
    have hi : 32*m - (e k).val = 2*k.val+2 := by
      change 32*m - (32*m - (2*k.val+2)) = 2*k.val+2
      omega
    unfold err
    rw [hi]
    exact trial_lower _ _ _ _
  have hs := sum_le_sum (s := univ) (fun k _ => hl k)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (miss (t*D))] at hs
  have hm : (4:ℝ) * ↑(∑ k ∈ range (16*m), miss (t*D) k) < 63*(m:ℝ) := by
    exact_mod_cast misses_bound ht hu h
  push_cast at hs hm
  change (32*(m:ℝ))/1024 ≤ ∑ i, err i
  linarith [Nat.cast_nonneg (α := ℝ) m]

end Dyadic

open RankLab.Dyadic in
theorem digits_exists (m : ℕ) (hm : 100 ≤ m) :
    ∃ (v : Fin (32*m) → ℝ) (d : Fin (32*m) → Bool),
      (∀ i, 1/(2:ℝ)^m ≤ v i ∧ v i ≤ 1) ∧
      (∀ i, 2*v i = (if d i then (1:ℝ) else 0) +
        if h : i.val+1 < 32*m then v ⟨i.val+1,h⟩ else 0) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ 2^(4*m) → ∀ z : Fin (32*m) → ℤ,
        (32*(m:ℝ))/1024 ≤ ∑ i, |(z i:ℝ) - (t:ℝ)*v i|) := by
  obtain ⟨D, _, hf, ht⟩ := Dyadic.choice m hm
  refine ⟨fun i => suffix D (32*m-i.val), fun i => digit D (32*m-(i.val+1)),
    fun i => suffix_bounds hf (by omega) (Nat.sub_le _ _), ?_,
    fun _ hl hu z => spread hl hu ht z⟩
  intro i
  dsimp only
  rw [show 32*m-i.val = 32*m-(i.val+1)+1 by omega, suffix_step]
  by_cases hi : i.val+1 < 32*m
  · simp [hi]
  · simp [hi, show 32*m-(i.val+1) = 0 by omega, suffix, Nat.mod_one]

end RankLab
