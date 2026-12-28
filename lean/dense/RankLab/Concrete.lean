module
public import RankLab.Bare

/-! Realization of the signed-partition graph. -/
@[expose] public section
noncomputable section
namespace RankLab.Dense
open Patterns

variable {J G : Type} {L : G → Type}

abbrev Node (J : Type) {G : Type} (L : G → Type) := J ⊕ Unit ⊕ (Σ g, L g × Bool)
abbrev job (j : J) : Node J L := .inl j
abbrev marker : Node J L := .inr (.inl ())
abbrev lit (g : G) (l : L g) (b : Bool) : Node J L := .inr (.inr ⟨g,l,b⟩)

def labels (J : Type) {G : Type} (L : G → Type) : Labels (Node J L) J L :=
  ⟨job, lit, marker⟩

variable (B : ∀ g, Partition J (L g))

def edge : Node J L → Node J L → Prop
  | .inl _, .inl _ => False
  | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ => True
  | .inl i, .inr (.inr ⟨g,l,b⟩) | .inr (.inr ⟨g,l,b⟩), .inl i =>
    (B g).part i = l ∧ (B g).sign i ≠ b
  | .inr (.inr ⟨g,l,b⟩), .inr (.inr ⟨k,t,c⟩) =>
    g ≠ k ∨ ((⟨g,l⟩ : Sigma L) = ⟨k,t⟩ ∧ b ≠ c)
  | _, _ => False

def graph : SimpleGraph (Node J L) where
  Adj := edge B
  symm := by
    constructor
    rintro (i|(_|⟨g,l,b⟩)) (j|(_|⟨k,t,c⟩)) <;> simp only [edge] <;> try exact id
    exact Or.imp Ne.symm (fun h => ⟨h.1.symm, h.2.symm⟩)
  loopless := by
    constructor
    rintro (i|(_|⟨g,l,b⟩)) <;> simp [edge]

@[simp] theorem adj_lit (g : G) (l t : L g) (b c : Bool) :
    (graph B).Adj (lit g l b) (lit g t c) ↔ l = t ∧ b ≠ c := by
  simp [graph, edge, lit]

@[simp] theorem adj_job_lit (i : J) (g : G) (l : L g) (b : Bool) :
    (graph B).Adj (job i) (lit g l b) ↔ (B g).part i = l ∧ (B g).sign i ≠ b := Iff.rfl

theorem adj_cross {g k : G} (h : g ≠ k) (l : L g) (t : L k) (b c : Bool) :
    (graph B).Adj (lit g l b) (lit k t c) := Or.inl h

variable [Fintype J] [Fintype G] [∀ g, Fintype (L g)]

def point (J : Type) {G : Type} [Fintype G] (L : G → Type) (d : ℝ) :
    Pt (Node J L)
  | .inl _ => 1/4 + d
  | .inr (.inl _) => 1/2
  | .inr (.inr _) => 1/(2 * Fintype.card G)

def score (r x : Pt (Node J L)) := ∑ i, r i * x i

theorem node_sum (f : Node J L → ℝ) :
    ∑ i, f i = (∑ j, f (job j)) + (f marker +
      ∑ g, ∑ l, (f (lit g l true) + f (lit g l false))) := by
  simp [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type,
    job, marker, lit]

theorem described (J : Type) {G : Type} [Fintype J] [Fintype G]
    (L : G → Type) [∀ g, Fintype (L g)] :
    Described (labels J L) (point J L) := by
  intro w t
  unfold val
  rw [node_sum]
  simp only [baseline, others, sales, slope, labels, job, marker, lit, point,
    ← add_mul, ← Finset.sum_mul]
  ring

variable [DecidableEq G]

def pattern (g : G) (s : L g → Bool) (x : J → ℝ) (y : ℝ) : Pt (Node J L)
  | .inl j => x j
  | .inr (.inl _) => y
  | .inr (.inr ⟨k,l,b⟩) =>
    if h : k = g then if s (h ▸ l) = b then 1 else 0 else 0

omit [Fintype J] [Fintype G] [∀ g, Fintype (L g)] in
@[simp] theorem pattern_lit (g : G) (s : L g → Bool) (x : J → ℝ) (y : ℝ)
    (l : L g) (b : Bool) :
    pattern g s x y (lit g l b) = if s l = b then 1 else 0 := by
  simp [pattern]

omit [Fintype J] [Fintype G] [∀ g, Fintype (L g)] in
theorem pattern_other {g k : G} (s : L g → Bool) (x : J → ℝ) (y : ℝ)
    (l : L k) (b : Bool) (h : k ≠ g) :
    pattern g s x y (lit k l b) = 0 := by
  simp [pattern, h]

omit [Fintype J] [Fintype G] [∀ g, Fintype (L g)] in
theorem pattern_stable (g : G) (s : L g → Bool) (x : J → ℝ) (y : ℝ)
    (hx : ∀ i, x i = 0 ∨ x i = 1) (hy : y = 0 ∨ y = 1)
    (ha : ∀ i, x i = 1 → y = 0 ∧ s ((B g).part i) = (B g).sign i) :
    pattern g s x y ∈ stableIncidence (graph B) := by
  have hgroup (k : G) (l : L k) (b : Bool)
      (h : pattern g s x y (lit k l b) = 1) : k = g :=
    Classical.byContradiction fun hne => zero_ne_one ((pattern_other s x y l b hne).symm.trans h)
  have hsign (l : L g) (b : Bool) (h : pattern g s x y (lit g l b) = 1) :
      s l = b := by simpa using h
  have hjob (i : J) (hi : x i = 1) (k : G) (l : L k) (b : Bool)
      (h : pattern g s x y (lit k l b) = 1) :
      ¬ (graph B).Adj (job i) (lit k l b) := by
    obtain rfl := hgroup k l b h
    rw [adj_job_lit]
    rintro ⟨rfl, hn⟩
    exact hn ((ha i hi).2.symm.trans (hsign _ b h))
  constructor
  · rintro (i|(_|⟨k,l,b⟩))
    · exact hx i
    · exact hy
    · by_cases h : k = g
      · subst k
        cases e : s l <;> cases b <;> simp [pattern, e]
      · simp [pattern, h]
  · rintro (i|(_|⟨k,l,b⟩)) hi (j|(_|⟨a,t,c⟩)) hj _ e
    · exact e
    · exact zero_ne_one ((ha i hi).1.symm.trans hj)
    · exact hjob i hi a t c hj e
    · exact zero_ne_one ((ha j hj).1.symm.trans hi)
    · exact e
    · exact e
    · exact hjob j hj k l b hi e.symm
    · exact e
    · obtain rfl := hgroup k l b hi
      obtain rfl := hgroup a t c hj
      obtain ⟨rfl, hn⟩ := (adj_lit B _ l t b c).mp e
      exact hn ((hsign _ _ hi).symm.trans (hsign _ _ hj))

theorem score_pattern (r : Pt (Node J L)) (g : G) (s : L g → Bool)
    (x : J → ℝ) (y : ℝ) :
    score r (pattern g s x y) = (∑ i, r (job i) * x i) +
      (r marker * y + ∑ l, r (lit g l (s l))) := by
  unfold score
  rw [node_sum, Finset.sum_eq_single g]
  · congr 2
    apply Finset.sum_congr rfl
    intro l _
    simp only [pattern_lit]
    cases s l <;> simp
  · intro k _ hk
    simp [pattern_other s x y _ _ hk]
  · simp


theorem options : Options (labels J L) B (qstab (graph B)) := by
  constructor
  · intro g s I
    let x := fun j => if I j then available (B g) s j else 0
    refine ⟨pattern g s x 0, ?_, ?_⟩
    · rw [qstab_lattice]
      refine pattern_stable B g s x 0 ?_ (Or.inl rfl) ?_
      · intro i
        cases h : I i <;> by_cases hs : s ((B g).part i) = (B g).sign i <;> simp [x, available, h, hs]
      · intro i hi
        cases h : I i <;> simp [x, available, h] at hi
        exact ⟨rfl, hi⟩
    · intro w
      change score (fun i => (w i : ℝ)) _ = _
      rw [score_pattern, mul_zero, zero_add]
      simp only [labels, sales, others, x, mul_comm]
  · intro g s
    refine ⟨pattern g s (fun _ => 0) 1, ?_, ?_⟩
    · rw [qstab_lattice]
      exact pattern_stable B g s _ _ (fun _ => Or.inl rfl) (Or.inr rfl) (by simp)
    · intro w
      change score (fun i => (w i : ℝ)) _ = _
      rw [score_pattern]
      simp [decline, labels, others]


omit [DecidableEq G] in
theorem start [Nonempty G] (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/4) :
    point J L d ∈ qstab (graph B) := by
  classical
  constructor
  · rintro (i|(_|a)) <;> simp only [point] <;> positivity
  intro C hC
  let f := fun i => if i ∈ C then point J L d i else 0
  let a := 1/(2 * (Fintype.card G : ℝ))
  have ha : 0 < a := by unfold a; positivity
  have hs : ∑ _ : G, a = 1/2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, a]
    field_simp
  have he : (∑ i ∈ C, point J L d i) = ∑ i, f i := by
    simp [f]
  have hf (g : G) (l : L g) (b : Bool) : f (lit g l b) ≤ a := by
    change (if lit g l b ∈ C then a else 0) ≤ a
    split
    · exact le_rfl
    · exact ha.le
  have hj (j : J) (h : job j ∈ C) : (∑ i, f (job i)) ≤ 1/2 := by
    rw [Fintype.sum_eq_single j]
    · simp [f, h, point]; linarith
    · intro k hk
      have hn : job k ∉ C := fun h' => hC h' h (by simpa [job])
      simp [f, hn]
  rw [he, node_sum]
  by_cases hm : marker ∈ C
  · have hn (g : G) (l : L g) (b : Bool) : lit g l b ∉ C :=
      fun h => hC h hm (by simp [lit, marker])
    have hm' : f marker = 1/2 := by simp [f, hm, point]
    have hu : (∑ i, f (job i)) ≤ 1/2 := by
      by_cases h : ∃ j, job j ∈ C
      · exact hj _ h.choose_spec
      · push Not at h
        simp [f, h]
    rw [hm']
    simp only [f, hn, ite_false, add_zero, Finset.sum_const_zero] at *
    linarith
  have hm' : f marker = 0 := by simp [f, hm]
  rw [hm', zero_add]
  by_cases h : ∃ j, job j ∈ C
  · obtain ⟨j, h⟩ := h
    have hg (g : G) : ∑ l, (f (lit g l true) + f (lit g l false)) ≤ a := by
      have hx (l : L g) (b : Bool) (hl : lit g l b ∈ C) :=
        (adj_job_lit B j g l b).mp (hC h hl (by simp [job, lit]))
      rw [Fintype.sum_eq_single (B g |>.part j)]
      · have hn : lit g ((B g).part j) ((B g).sign j) ∉ C :=
          fun hl => (hx _ _ hl).2 rfl
        have hz : f (lit g ((B g).part j) ((B g).sign j)) = 0 := by simp [f, hn]
        cases e : (B g).sign j <;> rw [e] at hz
        · rw [hz, add_zero]; exact hf _ _ _
        · rw [hz, zero_add]; exact hf _ _ _
      · intro l hl
        have hn (b : Bool) : lit g l b ∉ C := fun h' => hl (hx _ b h').1.symm
        simp [f, hn]
    linarith only [hj j h, (Finset.sum_le_sum (fun g _ => hg g)).trans hs.le]
  · push Not at h
    have hz : (∑ i, f (job i)) = 0 := by simp [f, h]
    have hg (g : G) (b : Bool) : (∑ l, f (lit g l b)) ≤ a := by
      by_cases he' : ∃ l, lit g l b ∈ C
      · obtain ⟨l, hl⟩ := he'
        rw [Fintype.sum_eq_single l]
        · exact hf _ _ _
        · intro t ht
          have hn : lit g t b ∉ C := fun h' =>
            ht ((adj_lit B g t l b b).mp (hC h' hl (by simpa [lit]))).1
          simp [f, hn]
      · push Not at he'
        simpa [f, he'] using ha.le
    rw [hz, zero_add]
    simp only [Finset.sum_add_distrib]
    linarith only [(Finset.sum_le_sum (fun g _ => hg g true)).trans hs.le,
      (Finset.sum_le_sum (fun g _ => hg g false)).trans hs.le]

end RankLab.Dense

