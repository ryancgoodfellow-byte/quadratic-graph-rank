module
public import RankLab.Concrete

/-! Explicit colorings of the full graph and every induced subgraph without the marker. -/
@[expose] public section
noncomputable section
namespace RankLab.Dense

open Patterns Finset

variable {J G : Type} {L : G → Type}
variable (B : ∀ g, Partition J (L g))

private theorem assemble {S : Set (Node J L)} {k : ℕ}
    (c : J → Fin k) (m : Fin k) (d : ∀ g, L g → Bool → Fin k)
    (hjm : ∀ i, job i ∈ S → marker ∈ S → c i ≠ m)
    (hjl : ∀ i g l b, job i ∈ S → lit g l b ∈ S →
      (graph B).Adj (job i) (lit g l b) → c i ≠ d g l b)
    (hll : ∀ g l b h t a, lit g l b ∈ S → lit h t a ∈ S →
      (graph B).Adj (lit g l b) (lit h t a) → d g l b ≠ d h t a) :
    colourableOn (graph B) S k := by
  let f : Node J L → Fin k
    | .inl i => c i
    | .inr (.inl _) => m
    | .inr (.inr ⟨g,l,b⟩) => d g l b
  refine ⟨fun i => f i.val, ?_⟩
  rintro ⟨i|(_|⟨g,l,b⟩),hi⟩ ⟨j|(_|⟨h,t,a⟩),hj⟩ e
  · exact False.elim e
  · exact hjm i hi hj
  · exact hjl i h t a hi hj e
  · exact (hjm j hj hi).symm
  · exact False.elim e
  · exact False.elim e
  · exact (hjl j g l b hj hi e.symm).symm
  · exact False.elim e
  · exact hll g l b h t a hi hj e

/-- Use one group for the marker and a second for each job's compatible sign. -/
theorem colour_full [Fintype G] (hg : 2 ≤ Fintype.card G) :
    colourableOn (graph B) Set.univ (2 * Fintype.card G) := by
  obtain ⟨g,h,hg⟩ := Fintype.exists_pair_of_one_lt_card hg
  let u : (G × Bool) ≃ Fin (2 * Fintype.card G) :=
    Fintype.equivOfCardEq (by simp [mul_comm])
  apply assemble B (fun i => u (g, (B g).sign i)) (u (h, false))
    (fun k _ b => u (k,b))
  · exact fun i _ _ e => hg (congrArg Prod.fst (u.injective e))
  · intro i k l b _ _ hadj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (u.injective he)
    exact ((adj_job_lit B _ _ _ _).mp hadj).2 rfl
  · intro k l b z t a _ _ hadj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (u.injective he)
    exact ((adj_lit B _ _ _ _ _).mp hadj).2 rfl

private theorem representatives (S : Set (Node J L)) (g : G) [Nonempty (L g)] :
    ∃ p : L g × (Bool → Bool),
      (∀ l b, lit g l b ∈ S → lit g p.1 (p.2 b) ∈ S) ∧
      (∀ l b a, lit g l b ∈ S → lit g l a ∈ S → b ≠ a → p.2 b ≠ p.2 a) := by
  by_cases hd : ∃ l : L g, ∀ b, lit g l b ∈ S
  · obtain ⟨l,hl⟩ := hd
    exact ⟨(l,id), fun _ b _ => hl b, fun _ _ _ _ _ h => h⟩
  have hn (l : L g) (b a : Bool) (hb : lit g l b ∈ S) (ha : lit g l a ∈ S)
      (hne : b ≠ a) : False := by
    apply hd
    refine ⟨l, ?_⟩
    intro c
    cases b <;> cases a <;> cases c <;> first | exact hb | exact ha | exact False.elim (hne rfl)
  by_cases hs : ∃ (l : L g) (b : Bool), lit g l b ∈ S
  · obtain ⟨l,b,hb⟩ := hs
    exact ⟨(l,fun _ => b), fun _ _ _ => hb,
      fun t a c ha hc h => False.elim (hn t a c ha hc h)⟩
  · exact ⟨(Classical.arbitrary _,id), fun l b h => False.elim (hs ⟨l,b,h⟩),
      fun _ _ _ _ _ h => h⟩

private theorem job_clique (i : J) {u v : Node J L} (hu : u ≠ marker) (hv : v ≠ marker)
    (e : (graph B).Adj (job i) u) (f : (graph B).Adj (job i) v) (hne : u ≠ v) :
    (graph B).Adj u v := by
  rcases u with j|(_|⟨g,l,b⟩)
  · exact False.elim e
  · exact False.elim (hu rfl)
  rcases v with j|(_|⟨h,t,a⟩)
  · exact False.elim f
  · exact False.elim (hv rfl)
  by_cases he : g = h
  · subst h
    obtain ⟨rfl, hb⟩ := (adj_job_lit B i g l b).mp e
    obtain ⟨rfl, ha⟩ := (adj_job_lit B i g t a).mp f
    exact (adj_lit B g _ _ b a).mpr ⟨rfl, fun h => hne (by rw [h])⟩
  · exact adj_cross B he l t b a

variable [Fintype J] [Fintype G] [∀ g, Fintype (L g)]

private theorem max_clique (S : Set (Node J L)) (hs : S.Nonempty) :
    ∃ C : Finset (Node J L), (C : Set _) ⊆ S ∧ (graph B).IsClique (C : Set _) ∧
      0 < #C ∧ ∀ D : Finset (Node J L), (D : Set _) ⊆ S →
        (graph B).IsClique (D : Set _) → #D ≤ #C := by
  classical
  let T := univ.filter fun D : Finset (Node J L) =>
    (D : Set _) ⊆ S ∧ (graph B).IsClique (D : Set _)
  obtain ⟨i,hi⟩ := hs
  have h : {i} ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [coe_singleton]
    exact ⟨Set.singleton_subset_iff.mpr hi, SimpleGraph.isClique_singleton _⟩
  obtain ⟨C,hC,hmax⟩ := exists_max_image T card ⟨_,h⟩
  obtain ⟨hsub,hcl⟩ := (mem_filter.mp hC).2
  exact ⟨C, hsub,hcl, by simpa using hmax _ h,
    fun D hd he => hmax D (mem_filter.mpr ⟨mem_univ _,hd,he⟩)⟩

private theorem spare_color {S : Set (Node J L)} (hm : marker ∉ S) {k : ℕ}
    (hk : 0 < k) (hmax : ∀ D : Finset (Node J L), (D : Set _) ⊆ S →
      (graph B).IsClique (D : Set _) → #D ≤ k)
    (f : Node J L → Fin k) (i : J) :
    ∃ c : Fin k, job i ∈ S → ∀ v ∈ S, (graph B).Adj (job i) v → c ≠ f v := by
  classical
  by_cases hi : job i ∈ S
  · let N := univ.filter fun v => v ∈ S ∧ (graph B).Adj (job i) v
    have hN (u) (hu : u ∈ N) := (mem_filter.mp hu).2
    have hn : (graph B).IsClique (N : Set _) := by
      intro u hu v hv hne
      obtain ⟨hs,e⟩ := hN u hu
      obtain ⟨ht,a⟩ := hN v hv
      exact job_clique B i (fun h => hm (h ▸ hs)) (fun h => hm (h ▸ ht)) e a hne
    have hc : (graph B).IsClique ((insert (job i) N : Finset _) : Set _) := by
      rw [coe_insert]
      exact hn.insert fun v hv _ => (hN v hv).2
    have hsub : ((insert (job i) N : Finset _) : Set _) ⊆ S := by
      rw [coe_insert]
      exact Set.insert_subset_iff.mpr ⟨hi, fun u hu => (hN u hu).1⟩
    have hne : job i ∉ N := fun h => (hN _ h).2.ne rfl
    have hlt := hmax _ hsub hc
    rw [card_insert_of_notMem hne] at hlt
    have hsize : #(N.image f) < #(univ : Finset (Fin k)) := by
      rw [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le (show #N < k from hlt)
    obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hsize
    exact ⟨c, fun _ v hv he h => hc (mem_image.mpr
      ⟨v,mem_filter.mpr ⟨mem_univ _, hv, he⟩,h.symm⟩)⟩
  · exact ⟨⟨0,hk⟩, fun h => False.elim (hi h)⟩

theorem perfect_except [∀ g, Nonempty (L g)] : perfectExcept (graph B) marker := by
  classical
  intro S hm
  by_cases hs : S.Nonempty
  · obtain ⟨C,hC,hcl,hk,hmax⟩ := max_clique B S hs
    refine ⟨C,hC,hcl,?_⟩
    choose p hp hp' using representatives S
    let r (g : G) (b : Bool) : Node J L := lit g (p g).1 ((p g).2 b)
    let D := univ.filter fun v : Node J L => v ∈ S ∧ ∃ g b, v = r g b
    have hd : (D : Set _) ⊆ S := fun _ h => (mem_filter.mp h).2.1
    have hdc : (graph B).IsClique (D : Set _) := by
      intro v hv w hw hne
      obtain ⟨g,b,rfl⟩ := (mem_filter.mp hv).2.2
      obtain ⟨k,a,rfl⟩ := (mem_filter.mp hw).2.2
      by_cases h : g = k
      · subst k
        exact (adj_lit B g _ _ _ _).mpr ⟨rfl, fun he => hne (by simp [r, he])⟩
      · exact adj_cross B h _ _ _ _
    have hle := hmax D hd hdc
    obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card D ≤ Fintype.card (Fin #C) by simpa)
    let f (v : Node J L) := if h : v ∈ D then u ⟨v,h⟩ else ⟨0,hk⟩
    have hf (v w : Node J L) (hv : v ∈ D) (hw : w ∈ D) (he : f v = f w) : v = w := by
      simp only [f, dite_eq_left hv, dite_eq_left hw] at he
      exact congrArg Subtype.val (u.injective he)
    have hd' (g : G) (l : L g) (b : Bool) (hl : lit g l b ∈ S) : r g b ∈ D :=
      mem_filter.mpr ⟨mem_univ _,hp g l b hl,g,b,rfl⟩
    let F : Node J L → Fin #C
      | .inr (.inr ⟨g,_,b⟩) => f (r g b)
      | _ => ⟨0,hk⟩
    choose c hc using spare_color B hm hk hmax F
    refine assemble B c ⟨0,hk⟩ (fun g _ b => f (r g b)) (fun _ _ h => False.elim (hm h))
      (fun i g l b hi hl e => hc i hi _ hl e) ?_
    intro g l b k t a hl ht e he
    have heq := hf _ _ (hd' _ _ _ hl) (hd' _ _ _ ht) he
    have h : g = k := by
      let idx : Node J L → Option G
        | .inr (.inr ⟨z,_,_⟩) => some z
        | _ => none
      exact Option.some.inj (congrArg idx heq)
    subst k
    obtain ⟨rfl,hne⟩ := (adj_lit B g l t b a).mp e
    exact hp' g _ _ _ hl ht hne (by simpa [r,lit] using heq)
  · refine ⟨∅, by simp, by simp, ?_⟩
    exact ⟨fun i => False.elim (hs ⟨_,i.property⟩), fun i => False.elim (hs ⟨_,i.property⟩)⟩

end RankLab.Dense
