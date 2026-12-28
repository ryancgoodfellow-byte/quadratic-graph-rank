module
public import RankLab.Packing
public import Mathlib.Algebra.BigOperators.Fin

/-! The two digit blocks and the matching groups. -/
@[expose] public section
noncomputable section
namespace RankLab.Packing

abbrev Block (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n
abbrev Kind := Unit ⊕ Bool ⊕ Fin 127 ⊕ Unit
variable {n : ℕ}
def ray (v : Pt (Fin n)) : Pt (Block n) := Sum.elim (fun _ => 1) (Sum.elim v v)
def shift (x : Pt (Fin n)) (i : Fin n) : ℝ :=
  if h : i.val+1 < n then x ⟨i.val+1,h⟩ else 0
def bit (d : Fin n → Bool) (i : Fin n) : ℝ := if d i then 1 else 0
def left (z : Pt (Block n)) (i : Fin n) := z (.inl i)
def mid (z : Pt (Block n)) (i : Fin n) := z (.inr (.inl i))
def right (z : Pt (Block n)) (i : Fin n) := z (.inr (.inr i))
def rho (d : Fin n → Bool) (z : Pt (Block n)) (i : Fin n) :=
  mid z i + right z i - shift (mid z) i - bit d i * left z i

theorem twins (v : Pt (Fin n)) : ∃ g : Group (Block n) (ray v), ∀ p,
    (∑ i, |mid (blend p) i - right (blend p) i|) ≤ energy g p := by
  let F : Fin n → Pt (Block n) := fun i =>
    Sum.elim (fun _ => 0) (Sum.elim (fun j => if j=i then 1 else 0)
      (fun j => if j=i then -1 else 0))
  have eq (i : Fin n) (z : Pt (Block n)) : ∑ j, F i j * z j = mid z i - right z i := by
    simp [F,Fintype.sum_sum_type,ite_mul,mid,right,sub_eq_add_neg]
  have s (k i) : F k i ≠ 0 → F k i = 1 ∨ F k i = -1 := by
    rcases i with i|i|i <;> simp only [F,Sum.elim_inl,Sum.elim_inr] <;> (try split_ifs) <;> norm_num
  have u (k l i) : F k i ≠ 0 → F l i ≠ 0 → k = l := by
    rcases i with i|i|i <;> simp [F] <;> grind
  obtain ⟨g,hg⟩ := pack (ray v) F s (fun k => ⟨.inr (.inl k), by simp [F]⟩)
    u (by intro k; rw [eq]; exact sub_self _)
  exact ⟨g,fun p => by simpa only [cost,eq] using hg p⟩

theorem matchRows (v : Pt (Fin n)) (e : Finset (Fin n × Fin n))
    (loop : ∀ x ∈ e, x.1 ≠ x.2)
    (disj : ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2) :
    ∃ g : Group (Block n) (ray v), ∀ p,
      (∑ x ∈ e, |left (blend p) x.1 - left (blend p) x.2|) ≤ energy g p := by
  let F : e → Pt (Block n) := fun x => Sum.elim (fun j =>
    (if j=x.val.1 then 1 else 0) - (if j=x.val.2 then 1 else 0)) (fun _ => 0)
  have eq (x : e) (z : Pt (Block n)) :
      ∑ j, F x j * z j = left z x.val.1 - left z x.val.2 := by
    simp [F,Fintype.sum_sum_type,sub_mul,ite_mul,Finset.sum_sub_distrib,left]
  have s (k i) : F k i ≠ 0 → F k i = 1 ∨ F k i = -1 := by
    rcases i with i|i
    · simp only [F, Sum.elim_inl]; split_ifs <;> norm_num
    · simp [F]
  have u (k l i) : F k i ≠ 0 → F l i ≠ 0 → k = l := by
    intro hk hl
    by_contra ne
    have cross := disj k k.property l l.property (fun h => ne (Subtype.ext h))
    rcases i with i|i <;> simp only [F,Sum.elim_inl,Sum.elim_inr] at hk hl <;> grind
  obtain ⟨g,hg⟩ := pack (ray v) F s
    (fun k => ⟨.inl k.val.1,by simp [F,loop k k.property]⟩)
    u (by intro k; rw [eq]; exact sub_self _)
  refine ⟨g,fun p => ?_⟩
  rw [← Finset.sum_attach]
  simpa only [cost,eq,Finset.univ_eq_attach] using hg p

theorem recurrence (v : Pt (Fin n)) (d : Fin n → Bool)
    (hv : ∀ i, 2*v i = bit d i + shift v i) (P : Fin n → Prop) [DecidablePred P]
    (sep : ∀ i j, P i → P j → i.val+1 ≠ j.val) :
    ∃ g : Group (Block n) (ray v), ∀ p,
      (∑ i : {i // P i}, |rho d (blend p) i|) ≤ energy g p := by
  let F : {i // P i} → Pt (Block n) := fun i =>
    Sum.elim (fun j => if j=i.val then -bit d i.val else 0)
      (Sum.elim (fun j => (if j=i.val then 1 else 0) -
        (if j.val = i.val.val+1 then 1 else 0))
        (fun j => if j=i.val then 1 else 0))
  have eq (i : {i // P i}) (z : Pt (Block n)) : ∑ j, F i j * z j = rho d z i := by
    have hs : (∑ j : Fin n, if j.val = i.val.val+1 then mid z j else 0) =
        shift (mid z) i := by
      unfold shift
      split
      · rename_i h
        have ee (j : Fin n) : j.val = i.val.val+1 ↔ j = ⟨i.val.val+1,h⟩ := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
        simp [ee]
      · exact Finset.sum_eq_zero fun j _ => by simp [show j.val ≠ i.val.val+1 by omega]
    unfold rho
    rw [← hs]
    simp [F,mid,left,right,Fintype.sum_sum_type,sub_mul,ite_mul,Finset.sum_sub_distrib]
    ring
  have s (k i) : F k i ≠ 0 → F k i = 1 ∨ F k i = -1 := by
    rcases i with i|i|i <;> simp only [F,bit,Sum.elim_inl,Sum.elim_inr] <;>
      split_ifs <;> norm_num
  have u (k l i) : F k i ≠ 0 → F l i ≠ 0 → k = l := by
    intro hk hl
    have a := sep k l k.property l.property
    have b := sep l k l.property k.property
    apply Subtype.ext
    rcases i with i|i|i <;> simp only [F,Sum.elim_inl,Sum.elim_inr] at hk hl <;>
      split_ifs at hk hl <;> norm_num at hk <;> norm_num at hl <;> omega
  have ker (i : {i // P i}) : ∑ j, F i j * ray v j = 0 := by
    rw [eq]
    change v i + v i - shift v i - bit d i * 1 = 0
    linarith [hv i]
  obtain ⟨g,hg⟩ := pack (ray v) F s (fun k => ⟨.inr (.inr k.val),by simp [F]⟩) u ker
  exact ⟨g,fun p => by simpa only [cost,eq] using hg p⟩

end RankLab.Packing
