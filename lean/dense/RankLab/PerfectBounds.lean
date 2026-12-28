module
public import RankLab.Concrete
public import RankLab.ConcreteFacet

/-! Clique bounds for the marker slices and optimization over the literal pairs. -/
@[expose] public section
noncomputable section
namespace RankLab.Dense.Slice

open Patterns Finset

variable {J G : Type} {L : G → Type}
variable (B : ∀ g, Partition J (L g))

abbrev blocker (i : J) (g : G) : Node J L :=
  lit g ((B g).part i) (!(B g).sign i)

theorem job_zero {x : Pt (Node J L)} (hx : x ∈ qstab (graph B))
    (hy : x marker = 1) (i : J) : x (job i) = 0 := by
  classical
  have he : (graph B).Adj (job i) marker := trivial
  have h := hx.2 {job i, marker} (by
    rw [coe_insert, coe_singleton]
    exact SimpleGraph.isClique_pair.mpr fun _ => he)
  simp [he.ne, hy] at h
  exact le_antisymm h (hx.1 _)

variable [Fintype G]

theorem job_bound {x : Pt (Node J L)} (hx : x ∈ qstab (graph B)) (i : J) :
    x (job i) + ∑ g, x (blocker B i g) ≤ 1 := by
  classical
  let C := univ.image (blocker B i)
  have he (g : G) : (graph B).Adj (job i) (blocker B i g) := by
    rw [blocker, adj_job_lit]
    exact ⟨rfl, by cases (B g).sign i <;> decide⟩
  have hc : (graph B).IsClique (C : Set _) := by
    intro u hu v hv hne
    obtain ⟨g,_,rfl⟩ := mem_image.mp hu
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    exact adj_cross B (fun h => hne (congrArg (blocker B i) h)) _ _ _ _
  have h' := hx.2 (insert (job i) C) (by
    rw [coe_insert]
    apply hc.insert
    intro v hv _
    obtain ⟨g,_,rfl⟩ := mem_image.mp hv
    exact he g)
  have hi : job i ∉ C := by
    intro h
    obtain ⟨g,_,hg⟩ := mem_image.mp h
    exact (he g).ne hg.symm
  have hinj : Function.Injective (blocker B i) := by
    intro g k h
    by_contra hne
    exact (adj_cross B hne _ _ _ _).ne h
  rw [sum_insert hi, sum_image hinj.injOn] at h'
  exact h'

def pair (x : Pt (Node J L)) (g : G) (l : L g) : ℝ :=
  x (lit g l true) + x (lit g l false)

theorem pair_bound {x : Pt (Node J L)} (hx : x ∈ qstab (graph B)) (t : ∀ g, L g) :
    ∑ g, pair x g (t g) ≤ 1 := by
  classical
  let f : G × Bool → Node J L := fun a => lit a.1 (t a.1) a.2
  have he (u v : G × Bool) (hne : u ≠ v) : (graph B).Adj (f u) (f v) := by
    rcases u with ⟨g,b⟩
    rcases v with ⟨k,a⟩
    by_cases hg : g = k
    · subst k
      exact (adj_lit B _ _ _ _ _).mpr ⟨rfl, fun h => hne (Prod.ext rfl h)⟩
    · exact adj_cross B hg _ _ _ _
  have hf : Function.Injective f := fun u v h => by
    by_contra hne
    exact (he u v hne).ne h
  have h := hx.2 (univ.image f) (by
    intro u hu v hv hne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨b,_,rfl⟩ := mem_image.mp hv
    exact he a b (fun h => hne (congrArg f h)))
  rw [sum_image hf.injOn, Fintype.sum_prod_type] at h
  simpa [f,pair] using h

variable [∀ g, Fintype (L g)]

def gain (w : ∀ g, L g → Bool → ℝ) (x : Pt (Node J L)) : ℝ :=
  ∑ g, ∑ l, (w g l true * x (lit g l true) + w g l false * x (lit g l false))

def value (r : Bool → ℝ) : Option Bool → ℝ
  | none => 0
  | some b => r b

/-- One group's optimal partial assignment dominates any feasible literal vector. -/
theorem gain_bound [Nonempty G] [∀ g, Nonempty (L g)] {x : Pt (Node J L)}
    (hx : x ∈ qstab (graph B)) (w : ∀ g, L g → Bool → ℝ) :
    ∃ (k : G) (s : L k → Option Bool), gain w x ≤ ∑ l, value (w k l) (s l) := by
  classical
  have ht (g : G) : ∃ t, ∀ l, pair x g l ≤ pair x g t := by
    obtain ⟨t,_,h⟩ := exists_max_image univ (pair x g) univ_nonempty
    exact ⟨t,fun l => h l (mem_univ _)⟩
  choose t ht using ht
  have hs (g : G) (l : L g) : ∃ a, ∀ b, value (w g l) b ≤ value (w g l) a := by
    obtain ⟨a,_,h⟩ := exists_max_image univ (value (w g l)) univ_nonempty
    exact ⟨a,fun b => h b (mem_univ _)⟩
  choose s hs using hs
  let v := fun g l => value (w g l) (s g l)
  let V := fun g => ∑ l, v g l
  have hv (g : G) (l : L g) : 0 ≤ v g l := hs g l none
  have hv' (g : G) (l : L g) (b : Bool) : w g l b ≤ v g l := hs g l (some b)
  obtain ⟨k,_,hk⟩ := exists_max_image univ V univ_nonempty
  have hn : 0 ≤ V k := sum_nonneg fun l _ => hv _ _
  refine ⟨k, s k, ?_⟩
  calc
    gain w x ≤ ∑ g, V g * pair x g (t g) := by
      refine sum_le_sum fun g _ => ?_
      unfold V
      rw [sum_mul]
      refine sum_le_sum fun l _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht g l) (hv g l))
      rw [pair, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (hv' _ _ _) (hx.1 _))
        (mul_le_mul_of_nonneg_right (hv' _ _ _) (hx.1 _))
    _ ≤ ∑ g, V k * pair x g (t g) := by
      exact sum_le_sum fun g hg => mul_le_mul_of_nonneg_right (hk g hg)
        (add_nonneg (hx.1 _) (hx.1 _))
    _ ≤ V k := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right hn (pair_bound B hx t)

variable [Fintype J] [∀ g, DecidableEq (L g)]

def adjusted (r : Pt (Node J L)) (p : J → ℝ) (g : G) (l : L g) (b : Bool) : ℝ :=
  r (lit g l b) - blockedMass B p g l b

def earned (r : Pt (Node J L)) (p : J → ℝ) (x : Pt (Node J L)) (i : J) : ℝ :=
  r (job i) * x (job i) + p i * ∑ g, x (blocker B i g)

theorem accounting (r : Pt (Node J L)) (p : J → ℝ) (x : Pt (Node J L)) :
    score r x = (∑ i, earned B r p x i) + (r marker * x marker + gain (adjusted B r p) x) := by
  have hg (g : G) :
      ∑ l, (blockedMass B p g l true * x (lit g l true) +
        blockedMass B p g l false * x (lit g l false)) = ∑ i, p i * x (blocker B i g) := by
    rw [sum_add_distrib, blocked_sum, blocked_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold blocker
    cases (B g).sign i <;> simp
  have hb : (∑ i, p i * ∑ g, x (blocker B i g)) =
      ∑ g, ∑ l, (blockedMass B p g l true * x (lit g l true) +
        blockedMass B p g l false * x (lit g l false)) := by
    simp_rw [hg, mul_sum]
    rw [sum_comm]
  rw [score, node_sum]
  simp only [earned, sum_add_distrib, gain, adjusted, sub_mul, sum_sub_distrib] at *
  rw [hb]
  ring

end RankLab.Dense.Slice
