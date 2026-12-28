module
public import RankLab.Core
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

open scoped ENat

/-! Research targets. A definition of a Prop supplies no inhabitant of it. -/
@[expose] public section
noncomputable section
namespace RankLab
variable {ι : Type} [Fintype ι]

/-- Use lower and upper rank comparisons directly, including round zero. -/
def Lower (f : Set (Pt ι) → Set (Pt ι)) (P : Set (Pt ι)) (a : ℝ) : Prop :=
  ∀ k : ℕ, (k:ℝ) < a → rounds f P k ≠ ih P

def Upper (f : Set (Pt ι) → Set (Pt ι)) (P : Set (Pt ι)) (a : ℝ) : Prop :=
  ∃ k : ℕ, (k:ℝ) ≤ a ∧ rounds f P k = ih P

def Grants (P : Set (Pt ι)) (H : ℝ) : Set (Pt ι) :=
  {x | x ∈ P ∧
    (∀ J : Set ι, J ≠ Set.univ → ∃ z ∈ ih P, ∀ i ∈ J, z i = x i) ∧
    ∀ w : Row ι, (∀ i, |(w i : ℝ)| ≤ H) → ∃ z ∈ ih P, val w x ≤ val w z}

theorem grants_ih (P : Set (Pt ι)) (H : ℝ) : ih (Grants P H) = ih P := by
  have h : Grants P H ∩ lattice ι = P ∩ lattice ι := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2⟩
    · intro hx
      have hi : x ∈ ih P := subset_convexHull ℝ _ hx
      exact ⟨⟨hx.1, fun _ _ => ⟨x, hi, fun _ _ => rfl⟩,
        fun _ _ => ⟨x, hi, le_rfl⟩⟩, hx.2⟩
  unfold ih
  rw [h]

def qstab (G : SimpleGraph ι) : Set (Pt ι) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ C : Finset ι, G.IsClique (C : Set ι) → ∑ i ∈ C, x i ≤ 1}

def stab (G : SimpleGraph ι) : Set (Pt ι) :=
  convexHull ℝ {x | (∀ i, x i = 0 ∨ x i = 1) ∧ G.IsIndepSet {i | x i = 1}}

def colourableOn (G : SimpleGraph ι) (S : Set ι) (k : ℕ) : Prop :=
  ∃ f : S → Fin k, ∀ i j : S, G.Adj i j → f i ≠ f j

def perfectExcept (G : SimpleGraph ι) (y : ι) : Prop :=
  ∀ S : Set ι, y ∉ S → ∃ C : Finset ι,
    (C : Set ι) ⊆ S ∧ G.IsClique (C : Set ι) ∧ colourableOn G S C.card

def vertexExact (G : SimpleGraph ι) (y : ι) : Prop :=
  convexHull ℝ {x ∈ qstab G | x y = 0 ∨ x y = 1} = stab G

def DenseTarget : Prop :=
  ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∃ K : ℕ, ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    ∃ (G : SimpleGraph (Fin N)) (y : Fin N),
      perfectExcept G y ∧ colourableOn G Set.univ K ∧ vertexExact G y ∧
      Lower cg (qstab G) (a * (N:ℝ)^2) ∧
      Lower cg (Grants (qstab G) ((2:ℝ)^(c*N))) (a * (N:ℝ)^2)

def dim (P : Set (Pt ι)) := Module.finrank ℝ (affineSpan ℝ P).direction

end RankLab
