module
public import RankLab.Transport
public import RankLab.Graph

/-! Transport of all dense conclusions along a bijection of vertices. -/
@[expose] public section
noncomputable section
namespace RankLab
namespace Reindex

variable {V W : Type} (e : V ≃ W)

def pushPt (x : Pt V) : Pt W := fun j => x (e.symm j)

@[simp] theorem cancel (x : Pt V) : pushPt e.symm (pushPt e x) = x := by
  funext i
  simp [pushPt]

@[simp] theorem cancel_inv (x : Pt W) : pushPt e (pushPt e.symm x) = x :=
  cancel e.symm x

theorem hull {P : Set (Pt V)} {Q : Set (Pt W)}
    (h : Set.MapsTo (pushPt e) P Q) :
    Set.MapsTo (pushPt e) (convexHull ℝ P) (convexHull ℝ Q) := by
  have hl : IsLinearMap ℝ (pushPt e) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  intro x hx
  have hi : pushPt e x ∈ pushPt e '' convexHull ℝ P := ⟨x, hx, rfl⟩
  rw [hl.image_convexHull] at hi
  exact convexHull_mono (Set.image_subset_iff.mpr h) hi

theorem integerHull {P : Set (Pt V)} {Q : Set (Pt W)}
    (h : Set.MapsTo (pushPt e) P Q) : Set.MapsTo (pushPt e) (ih P) (ih Q) := by
  apply hull
  rintro _ ⟨hx, z, rfl⟩
  exact ⟨h hx, fun j => z (e.symm j), rfl⟩

variable {Γ : SimpleGraph V} {Δ : SimpleGraph W}

theorem inv (h : ∀ i j, Δ.Adj (e i) (e j) ↔ Γ.Adj i j) :
    ∀ i j, Γ.Adj (e.symm i) (e.symm j) ↔ Δ.Adj i j := by
  intro i j
  simpa using (h (e.symm i) (e.symm j)).symm

theorem clique (h : ∀ i j, Δ.Adj (e i) (e j) ↔ Γ.Adj i j)
    {C : Finset V} (hc : Γ.IsClique (C : Set V)) :
    Δ.IsClique (C.map e.toEmbedding : Set W) := by
  intro i hi j hj hne
  obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨j,hj',rfl⟩ := Finset.mem_map.mp hj
  exact (h i j).mpr (hc hi' hj' (fun he => hne (congrArg e he)))

theorem relaxation (h : ∀ i j, Δ.Adj (e i) (e j) ↔ Γ.Adj i j) :
    Set.MapsTo (pushPt e) (qstab Γ) (qstab Δ) := by
  intro x hx
  refine ⟨fun j => hx.1 (e.symm j), ?_⟩
  intro C hc
  have hm := hx.2 _ (clique e.symm (inv e h) hc)
  rw [Finset.sum_map] at hm
  exact hm

theorem stable (h : ∀ i j, Δ.Adj (e i) (e j) ↔ Γ.Adj i j) :
    Set.MapsTo (pushPt e) (stab Γ) (stab Δ) := by
  rw [← ih_qstab, ← ih_qstab]
  exact integerHull e (relaxation e h)

theorem exact_slice (h : ∀ i j, Δ.Adj (e i) (e j) ↔ Γ.Adj i j)
    (y : V) (hv : vertexExact Γ y) : vertexExact Δ (e y) := by
  unfold vertexExact at *
  apply Set.Subset.antisymm
  · intro x hx
    have hi : pushPt e.symm x ∈ stab Γ := by
      rw [← hv]
      apply hull e.symm _ hx
      intro z hz
      exact ⟨relaxation _ (inv e h) hz.1, hz.2⟩
    simpa only [cancel_inv] using stable e h hi
  · intro x hx
    have hi := stable e.symm (inv e h) hx
    rw [← hv] at hi
    suffices pushPt e (pushPt e.symm x) ∈
        convexHull ℝ {z ∈ qstab Δ | z (e y) = 0 ∨ z (e y) = 1} by
      simpa only [cancel_inv] using this
    apply hull e _ hi
    intro z hz
    exact ⟨relaxation e h hz.1, by simpa [pushPt] using hz.2⟩

theorem colors (h : ∀ i j, Δ.Adj (e i) (e j) ↔ Γ.Adj i j)
    {S : Set W} {k : ℕ} (hc : colourableOn Γ (e ⁻¹' S) k) :
    colourableOn Δ S k := by
  obtain ⟨f,hf⟩ := hc
  let g : S → (e ⁻¹' S) := fun i => ⟨e.symm i, by simp⟩
  exact ⟨fun i => f (g i), fun i j hij => hf (g i) (g j) ((inv e h _ _).mpr hij)⟩

theorem perfect (h : ∀ i j, Δ.Adj (e i) (e j) ↔ Γ.Adj i j)
    (y : V) (hp : perfectExcept Γ y) : perfectExcept Δ (e y) := by
  intro S hy
  obtain ⟨C,hs,hc,hf⟩ := hp (e ⁻¹' S) hy
  refine ⟨C.map e.toEmbedding, ?_, clique e h hc, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact hs hi
  · rw [Finset.card_map]
    exact colors e h hf

variable [Fintype V] [Fintype W]

theorem value (w : Row W) (x : Pt V) :
    val w (pushPt e x) = val (fun i => w (e i)) x := by
  unfold val
  rw [← Equiv.sum_comp e (fun j => (w j : ℝ) * pushPt e x j)]
  simp [pushPt]

theorem pull : IntegralPull (pushPt e) := by
  intro w
  exact ⟨fun i => w (e i), 0, fun x => by simp [value]⟩

theorem grants {P : Set (Pt V)} {Q : Set (Pt W)} {H : ℝ}
    (h : Set.MapsTo (pushPt e) P Q) :
    Set.MapsTo (pushPt e) (Grants P H) (Grants Q H) := by
  intro x hx
  refine ⟨h hx.1, ?_, ?_⟩
  · intro S hs
    have hn : e ⁻¹' S ≠ Set.univ := by
      intro he
      apply hs
      apply Set.eq_univ_of_forall
      intro j
      have hj : e.symm j ∈ e ⁻¹' S := he.symm ▸ Set.mem_univ _
      simpa using hj
    obtain ⟨z, hz, he⟩ := hx.2.1 _ hn
    refine ⟨_, integerHull e h hz, fun i hi => he (e.symm i) ?_⟩
    simpa using hi
  · intro w hw
    obtain ⟨z,hz,he⟩ := hx.2.2 (fun i => w (e i)) (fun i => hw _)
    exact ⟨_, integerHull e h hz, by rw [value, value]; exact he⟩

theorem lower {P : Set (Pt V)} {Q : Set (Pt W)} {a : ℝ}
    (h : Set.MapsTo (pushPt e) P Q) (hi : Set.MapsTo (pushPt e.symm) Q P)
    (hb : Lower cg P a) : Lower cg Q a := by
  intro k hk eq
  apply hb k hk
  apply Set.Subset.antisymm
  · intro x hx
    have hm := cg_transport (pull e) h k hx
    rw [eq] at hm
    simpa only [cancel] using integerHull e.symm hi hm
  · intro x hx
    have hm := integerHull e h hx
    rw [← eq] at hm
    simpa only [cancel] using cg_transport (pull e.symm) hi k hm


end Reindex

open Reindex

theorem bare_to_fin {V : Type} [Fintype V] (Γ : SimpleGraph V) (a : ℝ)
    (hb : Lower cg (qstab Γ) a) :
    ∃ G : SimpleGraph (Fin (Fintype.card V)), Lower cg (qstab G) a := by
  let e := Fintype.equivFin V
  let G := Γ.comap e.symm
  have h : ∀ i j, G.Adj (e i) (e j) ↔ Γ.Adj i j := by
    intro i j
    change Γ.Adj (e.symm (e i)) (e.symm (e j)) ↔ _
    simp
  exact ⟨G, lower e (relaxation e h) (relaxation e.symm (inv e h)) hb⟩

theorem to_fin {V : Type} [Fintype V] (Γ : SimpleGraph V) (y : V)
    (K : ℕ) (H a : ℝ) (hp : perfectExcept Γ y) (hc : colourableOn Γ Set.univ K)
    (hv : vertexExact Γ y) (hb : Lower cg (qstab Γ) a)
    (hg : Lower cg (Grants (qstab Γ) H) a) :
    ∃ (G : SimpleGraph (Fin (Fintype.card V))) (z : Fin (Fintype.card V)),
      perfectExcept G z ∧ colourableOn G Set.univ K ∧ vertexExact G z ∧
      Lower cg (qstab G) a ∧ Lower cg (Grants (qstab G) H) a := by
  let e := Fintype.equivFin V
  let G := Γ.comap e.symm
  have h : ∀ i j, G.Adj (e i) (e j) ↔ Γ.Adj i j := by
    intro i j
    change Γ.Adj (e.symm (e i)) (e.symm (e j)) ↔ _
    simp
  have hf := relaxation e h
  have hi := relaxation e.symm (inv e h)
  exact ⟨G, e y, perfect e h y hp, colors e h hc, exact_slice e h y hv,
    lower e hf hi hb, lower e (grants e hf) (grants e.symm hi) hg⟩

end RankLab

