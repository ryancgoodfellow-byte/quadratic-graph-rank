module
public import RankLab.Rows

/-! An ℓ¹ inverse estimate, using only the existence of a comparison level. -/
@[expose] public section
noncomputable section
namespace RankLab.Packing
variable {n : ℕ}

theorem shift_le (x : Pt (Fin n)) :
    (∑ i, |shift x i|) ≤ ∑ i, |x i| := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => |x i|)]
    have he (i : Fin m) : shift x i.castSucc = x i.succ := by
      simp [shift, i.isLt]
      rfl
    simp only [he]
    have h0 : shift x (Fin.last m) = 0 := by simp [shift]
    simp [h0,abs_nonneg]

theorem oneCopy (v : Pt (Fin n)) (d : Fin n → Bool)
    (hv : ∀ i, 2*v i = bit d i + shift v i) (z : Pt (Block n)) (t : ℝ) :
    (∑ j, |z j - t * ray v j|) ≤ 3 *
      ((∑ i, |mid z i - right z i|) + (∑ i, |rho d z i|) + ∑ i, |left z i - t|) := by
  let x := fun i => mid z i - t * v i
  have bound (i : Fin n) : 2 * |x i| ≤ |shift x i| + |rho d z i| +
      |mid z i - right z i| + |left z i - t| := by
    have lin : shift x i = shift (mid z) i - t * shift v i := by
      unfold shift
      split <;> simp [x]
    have eq : 2 * x i = shift x i + rho d z i + (mid z i - right z i)
        + bit d i * (left z i - t) := by
      rw [lin]
      unfold x rho
      linarith only [congrArg (fun a => t*a) (hv i)]
    have hb : |bit d i * (left z i - t)| ≤ |left z i - t| := by
      unfold bit
      split <;> simp [abs_nonneg]
    rw [← abs_of_pos (by norm_num : (0:ℝ)<2), ← abs_mul, eq]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) hb)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  have hs := shift_le x
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show |right z i - t * v i| ≤ |x i| + |mid z i - right z i| by
      rw [abs_sub_comm (mid z i) (right z i),add_comm]
      exact abs_sub_le (right z i) (mid z i) (t * v i))
  rw [Finset.sum_add_distrib] at h'
  simp only [Fintype.sum_sum_type, ray, Sum.elim_inl, Sum.elim_inr, mul_one]
  unfold x at h hs h'
  unfold left mid right at *
  linarith [show 0 ≤ ∑ i, |rho d z i| from Finset.sum_nonneg fun _ _ => abs_nonneg _]

def drift {U : Type} [Fintype U] (p q : Pt U) (t : ℝ) := ∑ i, |p i - t*q i|

theorem twoCopies {U : Type} [Fintype U] (p : Pt (Jobs U)) (r : Pt U) (t : ℝ) :
    drift p (twice r) (t/2) ≤ drift (blend p) r t + ∑ i, |p (true,i) - p (false,i)| := by
  simp only [drift, Fintype.sum_prod_type, Fintype.sum_bool, twice,
    ← Finset.sum_add_distrib,blend]
  apply Finset.sum_le_sum
  intro i _
  generalize p (true,i) = a, p (false,i) = b, r i = c
  rw [abs_eq_max_neg, abs_eq_max_neg]
  have h := le_abs_self (a + b - t * c)
  have h' := neg_le_abs (a + b - t * c)
  have g := le_abs_self (a - b)
  have g' := neg_le_abs (a - b)
  simp only [max_def]
  split_ifs <;> linarith

abbrev Matrix (v : Pt (Fin n)) := Kind → Group (Block n) (ray v)
def RealBound (v : Pt (Fin n)) (f : Matrix v) :=
  ∀ p : Pt (Jobs (Block n)), ∃ t : ℝ,
    drift p (twice (ray v)) t / 3 ≤ ∑ g, energy (f g) p

theorem system_exists (v : Pt (Fin n)) (d : Fin n → Bool)
    (hv : ∀ i, 2*v i = bit d i + shift v i)
    (e : Fin 127 → Finset (Fin n × Fin n))
    (loop : ∀ g, ∀ x ∈ e g, x.1 ≠ x.2)
    (disj : ∀ g, ∀ x ∈ e g, ∀ y ∈ e g, x ≠ y →
      x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2)
    (bound : ∀ b : Fin n → ℝ, ∃ t : ℝ, (∑ i, |b i - t|) ≤
      ∑ g, ∑ x ∈ e g, |b x.1 - b x.2|) :
    ∃ f : Matrix v, RealBound v f := by
  obtain ⟨a,ha⟩ := twins v
  let P := fun i : Fin n => i.val % 2 = 0
  let _ : DecidablePred P := fun i => inferInstanceAs (Decidable (i.val % 2 = 0))
  obtain ⟨b,hb⟩ := recurrence v d hv P (by unfold P; intros; omega)
  obtain ⟨c,hc⟩ := recurrence v d hv (fun i => ¬ P i) (by unfold P; intros; omega)
  choose r hr using fun k => matchRows v (e k) (loop k) (disj k)
  obtain ⟨u,hu⟩ := copies (ray v)
  let f : Matrix v := Sum.elim (fun _ => a) (Sum.elim (fun t => if t then b else c)
    (Sum.elim r (fun _ => u)))
  refine ⟨f,fun p => ?_⟩
  obtain ⟨t,ht⟩ := bound (left (blend p))
  refine ⟨t/2,?_⟩
  have hm := ht.trans (Finset.sum_le_sum fun i _ => hr i p)
  have hbc := add_le_add (hb p) (hc p)
  rw [Fintype.sum_subtype_add_sum_subtype P (fun i => |rho d (blend p) i|)] at hbc
  have h := oneCopy v d hv (blend p) t
  have h2 := twoCopies p (ray v) t
  rw [← hu] at h2
  have pos : 0 ≤ energy u p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [f, Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_bool,
    Fintype.sum_unique,ite_true,Bool.false_eq_true,ite_false]
  change drift (blend p) (ray v) t ≤ _ at h
  linarith only [h,h2,hbc,ha p,hm,pos]

end RankLab.Packing
