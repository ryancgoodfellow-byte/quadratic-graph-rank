module
public import RankLab.DyadicRow
public import RankLab.Point
public import RankLab.Deletions
public import RankLab.Perfect
public import RankLab.Reindex

/-! Uniform constants, simultaneous grants, and a fixed separating facet. -/
@[expose] public section
noncomputable section
namespace RankLab.Packing
open RankLab.Dense

def exponent : ℝ := 1 / (32 * 793)
def cap (N : ℕ) : ℝ := (2:ℝ) ^ (exponent * N)
def depth (N : ℕ) : ℝ := alpha * (N:ℝ)^2

theorem room {m : ℕ} (hm : 100 ≤ m) : 192 * (m:ℝ) ≤ (2:ℝ)^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : (100:ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ,Nat.cast_succ]
    linarith

theorem cap_bound {m N : ℕ} (hm : 100 ≤ m) (hn : N ≤ 793*(32*m)) :
    (Fintype.card (Index (32*m)) : ℝ) * cap N ≤ (2:ℝ)^(2*m) := by
  have h : (N:ℝ) ≤ 793*(32*(m:ℝ)) := by exact_mod_cast hn
  have hpow : cap N ≤ (2:ℝ)^m := by
    unfold cap
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold exponent; linarith)
  rw [index_card,two_mul,pow_add]
  apply mul_le_mul _ hpow (by unfold cap; positivity) (by positivity)
  push_cast
  linarith [room hm]

theorem depth_bound {m N : ℕ} (hn : N ≤ 793*(32*m)) :
    depth N ≤ eta * (32*(m:ℝ))^2/128 := by
  have h : (N:ℝ) ≤ 793*(32*(m:ℝ)) := by exact_mod_cast hn
  unfold depth alpha
  calc
    _ ≤ eta / (128 * 793^2) * (793 * (32*(m:ℝ)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by norm_num [eta])
    _ = _ := by ring

def Witness {V : Type} [Fintype V] (Γ : SimpleGraph V) (r : Pt V) (b : ℝ) :=
  ∃ x : Pt V, b < ∑ i, r i * x i ∧
    ∀ k : ℕ, (k:ℝ) ≤ depth (Fintype.card V) →
      x ∈ rounds cg (Grants (qstab Γ) (cap (Fintype.card V))) k

theorem rank_pair {V : Type} [Fintype V] (Γ : SimpleGraph V) (r : Pt V) (b : ℝ)
    (facet : FullFacet Γ r b) (h : Witness Γ r b) :
    Lower cg (qstab Γ) (depth (Fintype.card V)) ∧
    Lower cg (Grants (qstab Γ) (cap (Fintype.card V))) (depth (Fintype.card V)) := by
  obtain ⟨x,hx,hr⟩ := h
  have out : x ∉ stab Γ := fun he => hx.not_ge (facet.valid x he)
  constructor
  · intro k hk he
    have hq := rounds_mono (f := cg) (fun _ _ h => cg_mono h)
      (show Grants (qstab Γ) (cap (Fintype.card V)) ⊆ qstab Γ from fun _ h => h.1) k (hr k hk.le)
    rw [he,ih_qstab] at hq
    exact out hq
  · intro k hk he
    have hq := hr k hk.le
    rw [he,ih_grants_qstab] at hq
    exact out hq

theorem bare_finite :
    ∃ a : ℝ, 0 < a ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      ∃ Γ : SimpleGraph (Fin N), Lower cg (qstab Γ) (a * (N:ℝ)^2) := by
  obtain ⟨a,h,hg⟩ := bare_unbounded
  refine ⟨a,h,fun n => ?_⟩
  obtain ⟨V,fin,Γ,hn,hb⟩ := hg n
  exact ⟨Fintype.card V,hn,bare_to_fin Γ _ hb⟩

theorem segment {m : ℕ} (hm : 1000000 ≤ m) {v : Pt (Fin (32*m))} (f : Matrix v)
    (hv : ∀ i, 1/(2:ℝ)^m ≤ v i ∧ v i ≤ 1)
    (hf : RealBound v f)
    (disc : Discrepancy (parts f) eta (32*m) ((2:ℝ)^(4*m)/2)) :
    Witness (graph (parts f)) (facetRow (parts f) (weights v)) (∑ j, weights v j) := by
  classical
  let _ : NeZero (32*m) := ⟨by omega⟩
  have hsize := (sizes f (by omega)).2
  have hp := weight_bounds v m hv
  have proper := deletions (parts f) m (by omega) kind_card.le
    (by rw [index_card]; omega) (fun g => (f g).onto)
    (weights v) hp (fun g => (f g).balanced) (surplus_bound f hf)
  have keep := granted_point m (by omega) (A := eta) (by norm_num [eta])
    (by norm_num [eta]) (big_eta hm) (described _ _) (options (parts f)) disc
    (fun d hd hu => start (parts f) d hd (hu.trans (small_step (by omega))))
    proper _ (cap_bound (by omega) hsize)
  let e := 1/(2:ℝ)^(2*m)/2^m
  refine ⟨point _ _ e,?_,fun k hk => keep k (hk.trans (depth_bound hsize))⟩
  change _ < score (facetRow (parts f) (weights v)) (point _ _ e)
  rw [score_point]
  have hpos : 0 < ∑ j, weights v j :=
    Finset.sum_pos (fun j _ => lt_of_lt_of_le (by positivity) (hp j).1) Finset.univ_nonempty
  exact lt_add_of_pos_right _ (mul_pos hpos (by unfold e; positivity))

end RankLab.Packing
