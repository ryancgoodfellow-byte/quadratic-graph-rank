module
public import RankLab.Graph
public import RankLab.DeletionsSeparation

/-! Attained support maxima for clique relaxations, their granted intersections,
and every finite CG iterate. -/
@[expose] public section
noncomputable section
namespace RankLab

variable {V : Type} [Fintype V] {P : Set (Pt V)}

omit [Fintype V] in
private theorem closed_all {I : Sort*} {p : I → Pt V → Prop}
    (h : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem val_continuous (w : Row V) : Continuous (val w) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- Used only on nonempty compact sets, where it is attained. -/
def supportMax (P : Set (Pt V)) (w : Row V) : ℝ := sSup (val w '' P)

theorem supportMax_attained (hne : P.Nonempty) (hc : IsCompact P) (w : Row V) :
    ∃ z ∈ P, val w z = supportMax P w ∧ ∀ y ∈ P, val w y ≤ val w z := by
  obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn hne (val_continuous w).continuousOn
  have hm := isMaxOn_iff.mp hmax
  have hg : IsGreatest (val w '' P) (val w z) := by
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm _ hy
  exact ⟨z,hz,hg.csSup_eq.symm,hm⟩

/-- Rounding every valid bound gives exactly the cut from the maximum. -/
theorem mem_cg_iff_max (hne : P.Nonempty) (hc : IsCompact P) (x : Pt V) :
    x ∈ cg P ↔ x ∈ P ∧ ∀ w : Row V, val w x ≤ (⌊supportMax P w⌋ : ℤ) := by
  constructor
  · intro h
    refine ⟨h.1, fun w => h.2 w _ ?_⟩
    obtain ⟨z,_,he,hm⟩ := supportMax_attained hne hc w
    exact fun y hy => (hm y hy).trans_eq he
  · rintro ⟨hx,h⟩
    refine ⟨hx, fun w b hb => (h w).trans ?_⟩
    obtain ⟨z,hz,he,_⟩ := supportMax_attained hne hc w
    exact_mod_cast Int.floor_mono (he.symm.trans_le (hb z hz))

theorem mem_cg_iff_attained (hne : P.Nonempty) (hc : IsCompact P) (x : Pt V) :
    x ∈ cg P ↔ x ∈ P ∧ ∀ w : Row V, ∃ z ∈ P,
      (∀ y ∈ P, val w y ≤ val w z) ∧ val w x ≤ (⌊val w z⌋ : ℤ) := by
  constructor
  · intro h
    refine ⟨h.1, fun w => ?_⟩
    obtain ⟨z,hz,_,hm⟩ := supportMax_attained hne hc w
    exact ⟨z,hz,hm,h.2 w _ hm⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx, fun w b hb => ?_⟩
    obtain ⟨z,hz,_,hle⟩ := h w
    exact hle.trans (by exact_mod_cast Int.floor_mono (hb z hz))

theorem cg_compact (hc : IsCompact P) : IsCompact (cg P) := by
  refine hc.of_isClosed_subset ?_ (fun _ h => h.1)
  unfold cg
  apply IsClosed.and hc.isClosed
  exact closed_all fun w => closed_all fun b => closed_all fun _ =>
    isClosed_le (val_continuous w) continuous_const

theorem cg_convex (hv : Convex ℝ P) : Convex ℝ (cg P) := by
  intro x hx y hy a b ha hb hab
  exact ⟨hv hx.1 hy.1 ha hb hab, fun w c h =>
    convex_halfSpace_le (val_linear w) (⌊c⌋ : ℤ) (hx.2 w c h) (hy.2 w c h) ha hb hab⟩

theorem cg_rounds_properties (hz : (0 : Pt V) ∈ P) (hc : IsCompact P)
    (hv : Convex ℝ P) (k : ℕ) :
    (rounds cg P k).Nonempty ∧ IsCompact (rounds cg P k) ∧ Convex ℝ (rounds cg P k) := by
  have hlat : (0 : Pt V) ∈ lattice V := ⟨0,by ext i; simp⟩
  refine ⟨⟨0,cg_lattice hz hlat k⟩,?_⟩
  induction k with
  | zero => exact ⟨hc,hv⟩
  | succ k ihk => exact ⟨cg_compact ihk.1,cg_convex ihk.2⟩

variable (Γ : SimpleGraph V)

omit [Fintype V] in
theorem zero_mem_qstab : (0 : Pt V) ∈ qstab Γ :=
  ⟨fun _ => le_rfl, fun C _ => by simp⟩

omit [Fintype V] in
theorem qstab_compact : IsCompact (qstab Γ) := by
  have hc : IsClosed (qstab Γ) := by
    unfold qstab
    apply IsClosed.and
    · exact closed_all fun i => isClosed_le continuous_const (continuous_apply i)
    · exact closed_all fun C => closed_all fun _ =>
        isClosed_le (continuous_finsetSum C fun i _ => continuous_apply i) continuous_const
  exact (isCompact_Icc (a := (0 : Pt V)) (b := 1)).of_isClosed_subset hc
    fun x hx => ⟨hx.1,qstab_le_one Γ hx⟩

omit [Fintype V] in
theorem qstab_convex : Convex ℝ (qstab Γ) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · intro C hC
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 C hC) ha)
          (mul_le_mul_of_nonneg_left (hy.2 C hC) hb)
      _ = 1 := by simpa

omit [Fintype V] in
theorem zero_mem_stab : (0 : Pt V) ∈ stab Γ := by
  rw [← ih_qstab]
  exact subset_convexHull ℝ _ ⟨zero_mem_qstab Γ, 0, by ext i; simp⟩

theorem stab_compact : IsCompact (stab Γ) := by
  refine (qstab_compact Γ).of_isClosed_subset (Dense.closed_stab Γ) ?_
  rw [← ih_qstab]
  exact convexHull_min (fun _ h => h.1) (qstab_convex Γ)

theorem mem_grants_iff_max (H : ℝ) (x : Pt V) :
    x ∈ Grants (qstab Γ) H ↔ x ∈ qstab Γ ∧
      (∀ S : Set V, S ≠ Set.univ → (fun i : S => x i) ∈ stab (Γ.induce S)) ∧
      ∀ w : Row V, (∀ i, |(w i : ℝ)| ≤ H) → val w x ≤ supportMax (stab Γ) w := by
  rw [mem_grants_qstab_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun w => ?_
  obtain ⟨z,hz,he,hm⟩ := supportMax_attained ⟨0,zero_mem_stab Γ⟩ (stab_compact Γ) w
  constructor
  · intro h hw
    obtain ⟨y,hy,hle⟩ := h hw
    exact hle.trans ((hm y hy).trans_eq he)
  · exact fun h hw => ⟨z,hz,(h hw).trans_eq he.symm⟩

theorem zero_mem_grants (H : ℝ) : (0 : Pt V) ∈ Grants (qstab Γ) H := by
  have hz : (0 : Pt V) ∈ ih (qstab Γ) := by rw [ih_qstab]; exact zero_mem_stab Γ
  exact ⟨zero_mem_qstab Γ, fun _ _ => ⟨0,hz,fun _ _ => rfl⟩,fun _ _ => ⟨0,hz,le_rfl⟩⟩

theorem grants_compact (H : ℝ) : IsCompact (Grants (qstab Γ) H) := by
  refine (qstab_compact Γ).of_isClosed_subset ?_ (fun _ h => h.1)
  have he : Grants (qstab Γ) H = {x | x ∈ qstab Γ ∧
      (∀ S : Set V, S ≠ Set.univ → (fun i : S => x i) ∈ stab (Γ.induce S)) ∧
      ∀ w : Row V, (∀ i, |(w i : ℝ)| ≤ H) → val w x ≤ supportMax (stab Γ) w} :=
    Set.ext (mem_grants_iff_max Γ H)
  rw [he]
  refine IsClosed.and (qstab_compact Γ).isClosed (IsClosed.and ?_ ?_)
  · refine closed_all fun S => closed_all fun _ => ?_
    exact (Dense.closed_stab (Γ.induce S)).preimage
      (continuous_pi fun i : S => (continuous_apply (A := fun _ : V => ℝ) i.val))
  · exact closed_all fun w => closed_all fun _ =>
      isClosed_le (val_continuous w) continuous_const

theorem grants_convex (H : ℝ) : Convex ℝ (Grants (qstab Γ) H) := by
  intro x hx y hy a b ha hb hab
  rw [mem_grants_iff_max] at hx hy ⊢
  refine ⟨qstab_convex Γ hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · intro S hs
    exact convex_convexHull ℝ (stableIncidence (Γ.induce S))
      (hx.2.1 S hs) (hy.2.1 S hs) ha hb hab
  · intro w hw
    exact convex_halfSpace_le (val_linear w) (supportMax (stab Γ) w)
      (hx.2.2 w hw) (hy.2.2 w hw) ha hb hab

omit [Fintype V] in
theorem qstab_properties :
    (qstab Γ).Nonempty ∧ IsCompact (qstab Γ) ∧ Convex ℝ (qstab Γ) :=
  ⟨⟨0,zero_mem_qstab Γ⟩,qstab_compact Γ,qstab_convex Γ⟩

theorem grants_properties (H : ℝ) :
    (Grants (qstab Γ) H).Nonempty ∧ IsCompact (Grants (qstab Γ) H) ∧
      Convex ℝ (Grants (qstab Γ) H) :=
  ⟨⟨0,zero_mem_grants Γ H⟩,grants_compact Γ H,grants_convex Γ H⟩

theorem qstab_rounds_properties (k : ℕ) :
    (rounds cg (qstab Γ) k).Nonempty ∧ IsCompact (rounds cg (qstab Γ) k) ∧
      Convex ℝ (rounds cg (qstab Γ) k) :=
  cg_rounds_properties (zero_mem_qstab Γ) (qstab_compact Γ) (qstab_convex Γ) k

theorem grants_rounds_properties (H : ℝ) (k : ℕ) :
    (rounds cg (Grants (qstab Γ) H) k).Nonempty ∧
      IsCompact (rounds cg (Grants (qstab Γ) H) k) ∧
      Convex ℝ (rounds cg (Grants (qstab Γ) H) k) :=
  cg_rounds_properties (zero_mem_grants Γ H) (grants_compact Γ H) (grants_convex Γ H) k

theorem qstab_next_iff_max (k : ℕ) (x : Pt V) :
    x ∈ rounds cg (qstab Γ) (k+1) ↔ x ∈ rounds cg (qstab Γ) k ∧
      ∀ w : Row V, val w x ≤ (⌊supportMax (rounds cg (qstab Γ) k) w⌋ : ℤ) :=
  mem_cg_iff_max (qstab_rounds_properties Γ k).1 (qstab_rounds_properties Γ k).2.1 x

theorem grants_next_iff_max (H : ℝ) (k : ℕ) (x : Pt V) :
    x ∈ rounds cg (Grants (qstab Γ) H) (k+1) ↔ x ∈ rounds cg (Grants (qstab Γ) H) k ∧
      ∀ w : Row V, val w x ≤ (⌊supportMax (rounds cg (Grants (qstab Γ) H) k) w⌋ : ℤ) :=
  mem_cg_iff_max (grants_rounds_properties Γ H k).1 (grants_rounds_properties Γ H k).2.1 x

end RankLab
