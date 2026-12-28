module
public import RankLab.Discrepancy
public import RankLab.ConcreteFacet

/-! Unconditional clique-start lower bound, with graph order as parameter. -/
@[expose] public section
noncomputable section
namespace RankLab.Packing
open RankLab.Dense
variable {n : ℕ} {v : Pt (Fin n)}

abbrev Vertices (f : Matrix v) := Node (Index n) (fun g => (f g).L)

theorem sizes (f : Matrix v) (hn : 1 ≤ n) :
    6*n ≤ Fintype.card (Vertices f) ∧ Fintype.card (Vertices f) ≤ 793*n := by
  have h (g : Kind) : Fintype.card ((f g).L × Bool) ≤ 3*n*2 := by
    rw [Fintype.card_prod,Fintype.card_bool]
    have hi := (f g).count
    simpa [Block,Fintype.card_sum,show n+(n+n) = 3*n by omega] using
      Nat.mul_le_mul_right 2 hi
  have hs := Finset.sum_le_sum (s := Finset.univ) fun g _ => h g
  rw [Finset.sum_const,Finset.card_univ,kind_card,smul_eq_mul] at hs
  unfold Vertices Node
  rw [Fintype.card_sum,index_card,Fintype.card_sum,Fintype.card_unit,Fintype.card_sigma]
  change 6*n ≤ 6*n + (1 + ∑ g : Kind, Fintype.card ((f g).L × Bool)) ∧
    6*n + (1 + ∑ g : Kind, Fintype.card ((f g).L × Bool)) ≤ 793*n
  omega

def alpha : ℝ := eta / (128 * 793^2)

theorem big_eta {m : ℕ} (hm : 1000000 ≤ m) : 4 ≤ eta * (32 * (m:ℝ)) := by
  have h : (1000000:ℝ) ≤ m := by exact_mod_cast hm
  unfold eta
  linarith

theorem small_step {m : ℕ} (hm : 10 ≤ m) : 1/(2:ℝ)^(2*m) ≤ 1/4 := by
  exact one_div_le_one_div_of_le (by norm_num)
    (by exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 2 ≤ 2*m)))

theorem bare_family {m : ℕ} (hm : 1000000 ≤ m) :
    ∃ (v : Pt (Fin (32*m))) (f : Matrix v),
      Lower cg (qstab (graph (parts f))) (alpha * (Fintype.card (Vertices f):ℝ)^2) := by
  classical
  let _ : NeZero (32*m) := ⟨by omega⟩
  obtain ⟨v,d,f,hv,_,_,hd⟩ := exists_system m (by omega)
  have pos (j) : 0 < weights v j := lt_of_lt_of_le (by positivity) (weight_bounds v m hv j).1
  refine ⟨v,f,bare_clique_quadratic (graph (parts f)) m (by omega) (A := eta)
    (by norm_num [eta]) (by norm_num [eta]) (big_eta hm) ?_
    (described _ _) (options (parts f)) hd ?_
    (outside (parts f) (weights v) pos (fun g => (f g).balanced))⟩
  · exact_mod_cast (sizes f (by omega)).2
  · exact fun d h h' => start (parts f) d h (h'.trans (small_step (by omega)))

/-- The order tends to infinity. There are no parameters supplied by a
graph constructor or a discrepancy oracle. -/
theorem bare_unbounded :
    ∃ a : ℝ, 0 < a ∧ ∀ N₀ : ℕ, ∃ (V : Type) (_ : Fintype V) (Γ : SimpleGraph V),
      N₀ ≤ Fintype.card V ∧ Lower cg (qstab Γ) (a * (Fintype.card V:ℝ)^2) := by
  refine ⟨alpha,by norm_num [alpha,eta],fun N₀ => ?_⟩
  obtain ⟨v,f,h⟩ := bare_family (m := N₀+1000000) (by omega)
  exact ⟨Vertices f,inferInstance,graph (parts f),
    le_trans (by omega) (sizes f (by omega)).1,h⟩

end RankLab.Packing
