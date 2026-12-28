module
public import RankLab.Threshold
public import RankLab.Unique

/-! All dense conclusions hold for one family. -/
@[expose] public section
noncomputable section
namespace RankLab.Packing
open RankLab.Dense

theorem anchors_total {n : ℕ} (v : Pt (Fin n)) (hv : ∀ i, 0 < v i) (hn : 2 ≤ n) :
    2 < ∑ j, weights v j := by
  have hp : 0 ≤ ∑ i, v i := Finset.sum_nonneg (fun i _ => (hv i).le)
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  simp [weights, twice, ray, Fintype.sum_sum_type, Fintype.sum_prod_type]
  linarith

structure Certificate {V : Type} [Fintype V] (Γ : SimpleGraph V) (y : V)
    (r : Pt V) (b : ℝ) (n : ℕ) : Prop where
  perfect : perfectExcept Γ y
  colors : colourableOn Γ Set.univ 262
  split : vertexExact Γ y
  only : ∀ z, z ≠ y → ¬ vertexExact Γ z
  facet : FullFacet Γ r b
  gcd : PrimitiveAt r b (2^n)
  survives : Witness Γ r b
  ordinary : Lower cg (qstab Γ) (depth (Fintype.card V))
  strengthened : Lower cg (Grants (qstab Γ) (cap (Fintype.card V))) (depth (Fintype.card V))

/-- The row and the right side are specified by the same balanced system
that constructs the graph. The order parameter is the actual vertex count. -/
theorem dense_family {m : ℕ} (hm : 1000000 ≤ m) :
    ∃ (v : Pt (Fin (32*m))) (f : Matrix v),
      6*(32*m) ≤ Fintype.card (Vertices f) ∧ Fintype.card (Vertices f) ≤ 793*(32*m) ∧
      Certificate (graph (parts f)) marker (facetRow (parts f) (weights v))
        (∑ j, weights v j) (32*m) := by
  classical
  let _ : NeZero (32*m) := ⟨by omega⟩
  obtain ⟨v,d,f,hv,hd,hf,disc⟩ := exists_system m (by omega)
  have hp := weight_bounds v m hv
  have pos (j) : 0 < weights v j := lt_of_lt_of_le (by positivity) (hp j).1
  have vp (i) : 0 < v i := lt_of_lt_of_le (by positivity) (hv i).1
  have onto (g) : Function.Surjective (parts f g).part := (f g).onto
  have bal (g) : ∀ l, Patterns.residual (parts f g) (weights v) l = 0 := (f g).balanced
  let _ : ∀ g, Nonempty (f g).L := fun g => ⟨(parts f g).part (true,.inl 0)⟩
  have hg : 2 ≤ Fintype.card Kind := by rw [kind_card]; decide
  obtain ⟨pe,col,sp⟩ := perfect_properties (parts f) hg
  rw [kind_card] at col
  have uniq := unique_marker (parts f) (weights v) hg pos (fun j => (hp j).2)
    (anchors_total v vp (by omega)) bal onto
  have fac := fullFacet (parts f) (weights v) pos bal onto (kernel hf)
  have wit := segment hm f hv hf disc
  have rank := rank_pair _ _ _ fac wit
  obtain ⟨lo,hi⟩ := sizes f (by omega)
  exact ⟨v,f,lo,hi,pe,col,sp,uniq,fac,primitive_row v d vp hd f,wit,rank.1,rank.2⟩

theorem dense_unbounded :
    0 < alpha ∧ 0 < exponent ∧ ∀ N₀ : ℕ,
      ∃ (V : Type) (_ : Fintype V) (Γ : SimpleGraph V) (y : V)
        (r : Pt V) (b : ℝ) (n : ℕ),
        N₀ ≤ Fintype.card V ∧ Certificate Γ y r b n := by
  refine ⟨by norm_num [alpha,eta],by norm_num [exponent],fun N₀ => ?_⟩
  obtain ⟨v,f,hlo,_,h⟩ := dense_family (m := N₀+1000000) (by omega)
  exact ⟨Vertices f,inferInstance,_,_,_,_,_,le_trans (by omega) hlo,h⟩

/-- The original finite-index target, obtained by coordinate relabelling. -/
theorem dense_target : DenseTarget := by
  obtain ⟨ha,hc,h⟩ := dense_unbounded
  refine ⟨alpha,exponent,ha,hc,262,fun N₀ => ?_⟩
  obtain ⟨V,fin,Γ,y,r,b,n,hn,c⟩ := h N₀
  exact ⟨Fintype.card V,hn,to_fin Γ y 262 _ _ c.perfect c.colors c.split
    c.ordinary c.strengthened⟩

end RankLab.Packing
