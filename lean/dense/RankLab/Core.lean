module
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Ordinary finite convex hulls, simultaneous pure integer cuts. -/
@[expose] public section
noncomputable section
namespace RankLab

abbrev Pt (ι : Type) := ι → ℝ
abbrev Row (ι : Type) := ι → ℤ
variable {ι : Type} [Fintype ι]

def val (w : Row ι) (x : Pt ι) : ℝ := ∑ i, (w i : ℝ) * x i

def lattice (ι : Type) : Set (Pt ι) := {x | ∃ z : Row ι, x = fun i => (z i : ℝ)}

def ih (P : Set (Pt ι)) := convexHull ℝ (P ∩ lattice ι)

lemma val_int (w : Row ι) {x : Pt ι} (hx : x ∈ lattice ι) :
    ∃ z : ℤ, val w x = z := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨∑ i, w i * u i, by simp [val]⟩

lemma val_linear (w : Row ι) : IsLinearMap ℝ (val w) := by
  constructor
  · intro x y
    simp [val, mul_add, Finset.sum_add_distrib]
  · intro a x
    simp [val, Finset.mul_sum, mul_left_comm]

/-- Every valid upper bound can be rounded. At an attained maximum
this is equivalent to rounding just the maximum. -/
def cg (P : Set (Pt ι)) : Set (Pt ι) :=
  {x | x ∈ P ∧ ∀ (w : Row ι) (b : ℝ), (∀ y ∈ P, val w y ≤ b) → val w x ≤ (⌊b⌋ : ℤ)}

def keep (P : Set (Pt ι)) (w : Row ι) (b : ℤ) : Set (Pt ι) :=
  {x | x ∈ P ∧ (val w x ≤ b ∨ (b : ℝ) + 1 ≤ val w x)}

def split (P : Set (Pt ι)) : Set (Pt ι) :=
  {x | ∀ w : Row ι, w ≠ 0 → ∀ b : ℤ, x ∈ convexHull ℝ (keep P w b)}

def rounds {X : Type} (f : Set X → Set X) (P : Set X) : ℕ → Set X
  | 0 => P
  | k+1 => f (rounds f P k)

lemma floor_cover {z b : ℝ} (h : z ≤ b) (hz : ∃ j : ℤ, z = j) :
    z ≤ (⌊b⌋ : ℤ) := by
  obtain ⟨j, rfl⟩ := hz
  exact_mod_cast (Int.le_floor.mpr h)

lemma cg_lattice {P : Set (Pt ι)} {x : Pt ι} (hx : x ∈ P) (hz : x ∈ lattice ι)
    (k : ℕ) : x ∈ rounds cg P k := by
  induction k with
  | zero => exact hx
  | succ k ihk =>
    exact ⟨ihk, fun w _ h => floor_cover (h x ihk) (val_int w hz)⟩

lemma split_lattice {P : Set (Pt ι)} {x : Pt ι} (hx : x ∈ P) (hz : x ∈ lattice ι)
    (k : ℕ) : x ∈ rounds split P k := by
  induction k with
  | zero => exact hx
  | succ k ihk =>
    intro w _ b
    apply subset_convexHull ℝ _
    refine ⟨ihk, ?_⟩
    obtain ⟨z, he⟩ := val_int w hz
    rw [he]
    rcases le_or_gt z b with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast (show b + 1 ≤ z by omega)

lemma cg_mono {P Q : Set (Pt ι)} (h : P ⊆ Q) : cg P ⊆ cg Q :=
  fun _ hx => ⟨h hx.1, fun w b hb => hx.2 w b fun y hy => hb y (h hy)⟩

lemma split_mono {P Q : Set (Pt ι)} (h : P ⊆ Q) : split P ⊆ split Q :=
  fun _ hx w hw b => convexHull_mono
    (show keep P w b ⊆ keep Q w b from fun _ hy => ⟨h hy.1, hy.2⟩) (hx w hw b)

lemma rounds_mono {X : Type} {f : Set X → Set X} (hf : Monotone f)
    {P Q : Set X} (h : P ⊆ Q) (k : ℕ) : rounds f P k ⊆ rounds f Q k := by
  induction k with
  | zero => exact h
  | succ k hk => exact hf hk

lemma cg_earlier {P : Set (Pt ι)} {k l : ℕ} (h : k ≤ l) :
    rounds cg P l ⊆ rounds cg P k := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ hk => exact fun _ hx => hk hx.1

end RankLab
