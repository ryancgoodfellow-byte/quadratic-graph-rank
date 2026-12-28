module
public import RankLab.Stability
public import RankLab.Digits
public import RankLab.Anchors

/-! Uniform integral estimate. Round to an actual anchor price, so the
multiplier budget follows from nonnegativity alone. -/
@[expose] public section
noncomputable section
namespace RankLab.Packing

abbrev Index (n : ℕ) := Jobs (Block n)
variable {n : ℕ}
def weights (v : Pt (Fin n)) := twice (ray v)
def eta : ℝ := 1 / (1024 * 1572)

theorem index_card (n : ℕ) : Fintype.card (Index n) = 6*n := by
  simp [Index, Jobs, Block, Fintype.card_prod, Fintype.card_sum]
  ring

theorem weight_bounds (v : Pt (Fin n)) (m : ℕ)
    (h : ∀ i, 1/(2:ℝ)^m ≤ v i ∧ v i ≤ 1) :
    ∀ j, 1/(2:ℝ)^m ≤ weights v j ∧ weights v j ≤ 1 := by
  rintro ⟨b,i|i|i⟩
  · change 1/(2:ℝ)^m ≤ 1 ∧ (1:ℝ) ≤ 1
    exact ⟨one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num)) |>.trans
      (by norm_num), le_rfl⟩
  · exact h i
  · exact h i

theorem anchor_bound (v : Pt (Fin n)) (p : Pt (Index n)) (t : ℝ) :
    (∑ a : Bool × Fin n, |p (a.1,.inl a.2) - t|) ≤ drift p (weights v) t := by
  simp only [drift, weights, twice, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro b _
  rw [Fintype.sum_sum_type]
  simp only [ray, Sum.elim_inl, mul_one]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem four_blocks (v : Pt (Fin n)) (p : Row (Index n)) (t : ℕ)
    (ht : ∀ z : Fin n → ℤ, (n:ℝ)/1024 ≤ ∑ i, |(z i:ℝ) - (t:ℝ)*v i|) :
    4 * ((n:ℝ)/1024) ≤ drift (fun j => p j) (weights v) t := by
  have h (b : Bool) : 2*((n:ℝ)/1024) ≤
      ∑ i : Block n, |(p (b,i):ℝ) - (t:ℝ) * ray v i| := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,two_mul]
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (add_le_add (ht (fun i => p (b,.inr (.inl i)))) (ht (fun i => p (b,.inr (.inr i)))))
  simp only [drift, weights, twice, Fintype.sum_prod_type, Fintype.sum_bool]
  linarith only [h true,h false]

theorem anchor_round [NeZero n] (v : Pt (Fin n)) (p : Row (Index n))
    (hq : ∀ j, 0 ≤ weights v j ∧ weights v j ≤ 1)
    (hp : ∀ j, 0 ≤ p j) (t : ℝ) :
    ∃ k : ℕ, (k:ℝ) ≤ (∑ j, (p j:ℝ)) ∧
      drift (fun j => p j) (weights v) k ≤ 4 * drift (fun j => p j) (weights v) t := by
  let x : Pt (Index n) := fun j => p j
  let pick := fun a : Bool × Fin n => x (a.1,.inl a.2)
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (fun a => |pick a - t|)
    Finset.univ_nonempty
  let k := (p (a.1,.inl a.2)).toNat
  have he : (k:ℝ) = pick a := by
    dsimp [k,pick,x]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hp _)]
  refine ⟨k, ?_, ?_⟩
  · rw [he]
    exact Finset.single_le_sum (f := x) (fun j _ => by unfold x; exact_mod_cast hp j)
      (Finset.mem_univ ((a.1,.inl a.2) : Index n))
  have h1 : 2 * (n:ℝ) * |(k:ℝ)-t| ≤ drift x (weights v) t := by
    have h := (Finset.sum_le_sum (s := Finset.univ) ha).trans (anchor_bound v x t)
    rw [he]
    simpa [Fintype.card_prod] using h
  have hb (j : Index n) : |x j - k * weights v j| ≤ |x j - t * weights v j| + |(k:ℝ)-t| := by
    refine (abs_sub_le _ (t * weights v j) _).trans (add_le_add le_rfl ?_)
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (hq j).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hq j).2
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,index_card,nsmul_eq_mul] at h2
  push_cast at h2
  change drift x (weights v) k ≤ 4 * drift x (weights v) t
  unfold drift at *
  linarith only [h1,h2]

def parts {v : Pt (Fin n)} (f : Matrix v) (g : Kind) := (f g).B

theorem kind_card : Fintype.card Kind = 131 := by
  simp [Kind,Fintype.card_sum]

theorem surplus_bound {v : Pt (Fin n)} (f : Matrix v) (hf : RealBound v f) (p : Pt (Index n)) :
    ∃ t : ℝ, drift p (weights v) t / 1572 ≤ Patterns.surplus (parts f) p := by
  obtain ⟨t,ht⟩ := hf p
  exact ⟨t, Patterns.surplus_lower (parts f) p
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) kind_card.le ht⟩

theorem uniform {m : ℕ} (hm : 100 ≤ m) (v : Pt (Fin (32*m)))
    (hv : ∀ i, 1/(2:ℝ)^m ≤ v i ∧ v i ≤ 1)
    (spread : ∀ t : ℕ, 1 ≤ t → t ≤ 2^(4*m) → ∀ z : Fin (32*m) → ℤ,
      (32*(m:ℝ))/1024 ≤ ∑ i, |(z i:ℝ) - (t:ℝ)*v i|)
    (f : Matrix v) (hf : RealBound v f) :
    Discrepancy (parts f) eta (32*m) ((2:ℝ)^(4*m)/2) := by
  let _ : NeZero (32*m) := ⟨by omega⟩
  intro p hp hT
  let x : Pt (Index (32*m)) := fun j => p j
  have hq (j) := weight_bounds v m hv j
  obtain ⟨t,ht⟩ := surplus_bound f hf x
  obtain ⟨k,hk,hr⟩ := anchor_round v p
    (fun j => ⟨le_trans (by positivity) (hq j).1,(hq j).2⟩) hp t
  have upper : k ≤ 2^(4*m) := by
    have h : (k:ℝ) ≤ 2^(4*m) := by linarith
    exact_mod_cast h
  change drift x (weights v) k ≤ 4 * drift x (weights v) t at hr
  change eta * min (∑ j, x j) (32*m) ≤ Patterns.surplus (parts f) x
  unfold eta
  by_cases hz : k = 0
  · subst k
    have hx (j) : 0 ≤ x j := by unfold x; exact_mod_cast hp j
    have heq : drift x (weights v) 0 = ∑ j, x j := by
      simp [drift,abs_of_nonneg (hx _)]
    rw [Nat.cast_zero,heq] at hr
    linarith only [ht,hr,min_le_left (∑ j, x j) (32*(m:ℝ)), Finset.sum_nonneg
      (s := Finset.univ) (fun j _ => hx j)]
  · have hf4 := four_blocks v p k (by simpa using spread k (by omega) upper)
    change 4 * ((↑(32*m:ℕ):ℝ)/1024) ≤ drift x (weights v) k at hf4
    push_cast at hf4
    linarith only [ht,hr,hf4,min_le_right (∑ j, x j) (32*(m:ℝ))]

theorem exists_system (m : ℕ) (hm : 100 ≤ m) :
    ∃ (v : Pt (Fin (32*m))) (d : Fin (32*m) → Bool) (f : Matrix v),
      (∀ i, 1/(2:ℝ)^m ≤ v i ∧ v i ≤ 1) ∧
      (∀ i, 2*v i = bit d i + shift v i) ∧ RealBound v f ∧
      Discrepancy (parts f) eta (32*m) ((2:ℝ)^(4*m)/2) := by
  obtain ⟨v,d,hv,hd,hs⟩ := digits_exists m hm
  obtain ⟨e,hl,hi,hb⟩ := anchors_exist (32*m) (by omega)
  obtain ⟨f,hf⟩ := system_exists v d hd e hl hi hb
  exact ⟨v,d,f,hv,hd,hf,uniform hm v hv hs f hf⟩

end RankLab.Packing
