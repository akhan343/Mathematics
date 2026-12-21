module
public import SP03.PlaneClosed

/-! A square-zero commutant prevents a drop of rank over independent diagonal data. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


variable {d : Idx m → ℂ}
def products (d : Idx m → ℂ) : Fin m → ℂ := fun i => d (.inl i)*d (.inr i)
def removed (d : Idx m → ℂ) (i : Idx m) := fun j => d j - d j*selector i j

theorem distinct_data (a : AlgebraicIndependent ℚ d) :
    (∀ i, d i ≠ 0) ∧ Function.Injective (fun i => d i * d i) ∧
      Function.Injective (products d) := by
  open MvPolynomial in
    have v (i : Idx m) : d i ≠ 0 := by
      intro e
      have h : MvPolynomial.X i = (0:MvPolynomial (Idx m) ℚ) := a (by simp [e])
      exact X_ne_zero i h
    refine ⟨v,?_,?_⟩
    · intro i j e
      have h : MvPolynomial.X i * MvPolynomial.X i = (MvPolynomial.X j * MvPolynomial.X j :
          MvPolynomial (Idx m) ℚ) := a (by simpa using e)
      by_contra ne
      have s := congrArg (MvPolynomial.eval (fun k => if k=i then (1:ℚ) else 0)) h
      simp [Ne.symm ne] at s
    · intro i j e
      have h : MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i) =
          (MvPolynomial.X (.inl j) * MvPolynomial.X (.inr j) : MvPolynomial (Idx m) ℚ) :=
        a (by simpa [products] using e)
      by_contra ne
      have s := congrArg (MvPolynomial.eval (fun k => if k=Sum.inl j then (0:ℚ) else 1)) h
      simp [ne] at s

theorem removed_simple (a : AlgebraicIndependent ℚ d) (i : Idx m) :
    Function.Injective (products (removed d i)) := by
  obtain ⟨v,_,h⟩ := distinct_data a
  have k (j) : products (removed d i) j = if j=Pencil.halfIdx i then 0 else products d j := by
    cases i with
    | inl u => by_cases b : j=u <;> simp [products,removed,selector,Pencil.halfIdx,b]
    | inr u => by_cases b : j=u <;> simp [products,removed,selector,Pencil.halfIdx,b]
  have t (j) : products d j ≠ 0 := mul_ne_zero (v _) (v _)
  intro j l e
  rw [k,k] at e
  split_ifs at e with a b b
  · exact a.trans b.symm
  · exact False.elim (t l e.symm)
  · exact False.elim (t j e)
  · exact h e

theorem op_diag (d : Idx m → ℂ) : op (diagonal d)=paired (products d) := by
  have h : std m ℂ*diagonal d=diagonal (d ∘ Sum.swap)*std m ℂ := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    rcases i with i|i <;> rcases j with j|j <;>
      simp [std_blocks,Matrix.one_apply] <;> split_ifs <;> simp_all
  rw [op,gram,diagonal_transpose,← Matrix.mul_assoc,← Matrix.mul_assoc,h,
    Matrix.mul_assoc (diagonal _),std_square,Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,
    neg_neg,diagonal_mul_diagonal,Pencil.paired_diag]
  congr 1
  funext i; cases i <;> simp [Pencil.halfIdx,products,mul_comm]

theorem permitted (s : Function.Injective (products d)) : ¬Blocked (diagonal d) := by
  rintro ⟨W,n,v⟩
  have k : Series.Frame (diagonal d) 1 (products d) :=
    ⟨by simp,by simp [Sp],s,by rw [op_diag,Matrix.one_mul,Matrix.mul_one]⟩
  exact n (k.nil_zero v.1 v.2.2 v.2.1)

theorem remaining (a : AlgebraicIndependent ℚ d) (c : central (diagonal d) X)
    (r : X.rank=1) : ∃ i, diagonal d-X=diagonal (removed d i) := by
  obtain ⟨v,b,_⟩ := distinct_data a
  have t : IsUnit (diagonal d).det := by
    rw [det_diagonal,isUnit_iff_ne_zero,Finset.prod_ne_zero_iff]; exact fun i _ => v i
  let P := (diagonal d)⁻¹*X
  have p : diagonal d * P=X := mul_nonsing_inv_cancel_left _ _ t
  have h := (central_projector (P:=P) t).mp (by rw [p]; exact ⟨c,r⟩)
  rw [diagonal_transpose,diagonal_mul_diagonal] at h
  obtain ⟨i,e⟩ := (projection_iff (R:=1) (by simp) b (by simp) (by simp)).mp h
  rw [Matrix.mul_one,Matrix.one_mul] at e
  refine ⟨i,?_⟩
  rw [← p,e,diagonal_mul_diagonal,diagonal_sub]
  rfl

theorem no_drop (a : AlgebraicIndependent ℚ d) (v : candidate (diagonal d) X) :
    X.rank=2 := by
  obtain ⟨c,r,h⟩ := v
  interval_cases w : X.rank
  · rw [rank_zero_iff.mp w,sub_zero] at h
    exact False.elim (permitted (distinct_data a).2.2 h)
  · obtain ⟨i,e⟩ := remaining a c w
    rw [e] at h
    exact False.elim (permitted (removed_simple a i) h)
  · rfl

theorem finite_limit {α : Type} {l : Filter α} [l.NeBot] {u z : α → ComplexMat m}
    (a : AlgebraicIndependent ℚ d) (hu : Tendsto u l (𝓝 (diagonal d))) (hz : Tendsto z l (𝓝 X))
    (s : ∀ᶠ i in l, central (u i) (z i) ∧ (z i).rank=2) :
    central (diagonal d) X ∧ X.rank=2 :=
  ⟨(candidate_of hu hz s).1,no_drop a (candidate_of hu hz s)⟩

end SP03.Series.Gauge.Plane
end

