module
public import RankLab.Targets

/-! Integer points of the clique relaxation and coordinate projections of the stable set polytope. -/
@[expose] public section
noncomputable section
namespace RankLab

variable {ι : Type} (G : SimpleGraph ι)

/-- Characteristic vectors of independent sets. -/
def stableIncidence : Set (Pt ι) :=
  {x | (∀ i, x i = 0 ∨ x i = 1) ∧ G.IsIndepSet {i | x i = 1}}

lemma qstab_le_one {x : Pt ι} (hx : x ∈ qstab G) (i : ι) : x i ≤ 1 := by
  simpa using hx.2 {i} (by rw [Finset.coe_singleton]; exact SimpleGraph.isClique_singleton i)

/-- Singletons and edges force the support of a lattice point to be independent.
Conversely an independent set meets any clique in at most one vertex. -/
theorem qstab_lattice : qstab G ∩ lattice ι = stableIncidence G := by
  classical
  ext x
  constructor
  · rintro ⟨hx, z, rfl⟩
    constructor
    · intro i
      have hlo : 0 ≤ z i := by exact_mod_cast (show 0 ≤ (z i : ℝ) from hx.1 i)
      have hhi : z i ≤ 1 := by exact_mod_cast (show (z i : ℝ) ≤ 1 from qstab_le_one G hx i)
      change (z i : ℝ) = 0 ∨ (z i : ℝ) = 1
      exact_mod_cast (show z i = 0 ∨ z i = 1 by omega)
    · intro i hi j hj _ hij
      change (z i : ℝ) = 1 at hi
      change (z j : ℝ) = 1 at hj
      have h := hx.2 {i, j} (by
        rw [Finset.coe_insert, Finset.coe_singleton]
        exact SimpleGraph.isClique_pair.mpr fun _ => hij)
      simp [hij.ne, hi, hj] at h
      exact one_pos.not_ge h
  · rintro ⟨hb, hs⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      rcases hb i with hi | hi <;> simp [hi]
    · intro C hc
      by_cases h : ∃ i ∈ C, x i = 1
      · obtain ⟨i, hi, hxi⟩ := h
        rw [Finset.sum_eq_single_of_mem i hi, hxi]
        intro j hj hji
        exact (hb j).resolve_right fun hxj => hs hxj hxi hji (hc hj hi hji)
      · have hz : ∀ i ∈ C, x i = 0 :=
          fun i hi => (hb i).resolve_right fun hxi => h ⟨i, hi, hxi⟩
        rw [Finset.sum_eq_zero hz]
        exact zero_le_one
    · refine ⟨fun i => if x i = 1 then 1 else 0, ?_⟩
      funext i
      rcases hb i with hi | hi <;> simp [hi]

theorem ih_qstab : ih (qstab G) = stab G := by
  unfold ih
  rw [qstab_lattice]
  rfl

theorem ih_grants_qstab [Fintype ι] (H : ℝ) :
    ih (Grants (qstab G) H) = stab G := by
  rw [grants_ih, ih_qstab]

/-- Restricting an independent set to a vertex subset gives precisely the
independent sets in its induced subgraph. Lift by assigning zero outside. -/
lemma stableIncidence_projection (J : Set ι) :
    (fun x : Pt ι => fun i : J => x i) '' stableIncidence G =
      stableIncidence (G.induce J) := by
  classical
  ext y
  constructor
  · rintro ⟨x, ⟨hb, hs⟩, rfl⟩
    refine ⟨fun i => hb i, ?_⟩
    intro i hi j hj hij hadj
    exact hs hi hj (fun he => hij (Subtype.ext he)) hadj
  · rintro ⟨hb, hs⟩
    let x : Pt ι := fun i => if hi : i ∈ J then y ⟨i, hi⟩ else 0
    have hx (i : ι) (hi : x i = 1) : ∃ h : i ∈ J, y ⟨i, h⟩ = 1 := by
      by_cases h : i ∈ J
      · exact ⟨h, by simpa [x, h] using hi⟩
      · simp [x, h] at hi
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro i
      by_cases h : i ∈ J
      · simpa [x, h] using hb ⟨i, h⟩
      · simp [x, h]
    · intro i hi j hj hij hadj
      obtain ⟨h, hy⟩ := hx i hi
      obtain ⟨k, hz⟩ := hx j hj
      exact hs (x := ⟨i, h⟩) hy (y := ⟨j, k⟩) hz
        (fun he => hij (congrArg Subtype.val he)) hadj
    · funext i
      simp [x, i.property]

/-- Coordinate restriction commutes with forming the stable set polytope. -/
theorem stab_projection (J : Set ι) :
    (fun x : Pt ι => fun i : J => x i) '' stab G = stab (G.induce J) := by
  have h : IsLinearMap ℝ (fun x : Pt ι => fun i : J => x i) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  change _ '' convexHull ℝ (stableIncidence G) = _
  rw [h.image_convexHull, stableIncidence_projection]
  rfl

theorem mem_stab_projection_iff (J : Set ι) (x : Pt ι) :
    (∃ z ∈ stab G, ∀ i ∈ J, z i = x i) ↔ (fun i : J => x i) ∈ stab (G.induce J) := by
  rw [← stab_projection]
  constructor
  · rintro ⟨z, hz, he⟩
    exact ⟨z, hz, funext fun i => he i i.property⟩
  · rintro ⟨z, hz, he⟩
    exact ⟨z, hz, fun i hi => congrFun he ⟨i, hi⟩⟩

theorem mem_grants_qstab_iff [Fintype ι] (H : ℝ) (x : Pt ι) :
    x ∈ Grants (qstab G) H ↔ x ∈ qstab G ∧
      (∀ J : Set ι, J ≠ Set.univ → (fun i : J => x i) ∈ stab (G.induce J)) ∧
      ∀ w : Row ι, (∀ i, |(w i : ℝ)| ≤ H) → ∃ z ∈ stab G, val w x ≤ val w z := by
  simp only [Grants, Set.mem_ofPred_eq, ih_qstab, mem_stab_projection_iff]

end RankLab
