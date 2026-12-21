module
public import SP03.GaugePolynomial
public import SP03.WeightedDegree

/-! Exact generic degree as a sum of counts in 2r² variables.
No assumption on the specialized solutions or their simplicity. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ}

variable {U : ComplexMat m} {E : Thin m r} {p : Args r}

theorem zero_error (A : Thin m r) (d : ℂ) (q : d ≠ 0) (X : Sq r ℂ) :
    error (std m ℂ) (d • A) d (sym X) = 0 ↔ Aᵀ*A=sym X ∧ Aᵀ*std m ℂ*A=0 := by
  have a : (Aᵀ*A-sym X)ᵀ=Aᵀ*A-sym X := by
    rw [transpose_sub,transpose_mul,transpose_transpose,sym,transpose_smul,transpose_add,
      transpose_transpose,add_comm X]
  have b : (Aᵀ*std m ℂ*A)ᵀ = -(Aᵀ*std m ℂ*A) := by
    rw [transpose_mul,transpose_mul,std_transpose,transpose_transpose,Matrix.neg_mul,
      Matrix.mul_neg,Matrix.mul_assoc]
  simp only [error,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two,
    ← smul_sub,← smul_add,smul_eq_zero,mul_ne_zero q q,false_or]
  constructor
  · intro z
    have t := project a b
    rw [z] at t
    have u := t.1.symm
    have v := t.2.symm
    simp only [sym,alt,transpose_zero,sub_zero,add_zero,smul_zero] at u v
    exact ⟨sub_eq_zero.mp u,v⟩
  · rintro ⟨u,v⟩
    rw [u,sub_self,v,add_zero]

theorem scale_cramer (h : IsUnit (system E U p).det) :
    cramer (system E U p) E = (system E U p).det • values E U p := by
  rw [cramer,show (system E U p).adjugate = (system E U p).det • (system E U p)⁻¹ by
    calc
      _ = ((system E U p).adjugate*(system E U p))*(system E U p)⁻¹ := by
        rw [Matrix.mul_assoc,mul_nonsing_inv _ h,mul_one]
      _ = _ := by rw [adjugate_mul,Matrix.smul_mul,Matrix.one_mul],smul_mulVec]
  rfl

def locus (E : Thin m r) (U : ComplexMat m) (p : Args r) :=
  passes (transport (MvPolynomial.eval (input p)) (polynomials E U))

theorem active (w : locus E U p) : IsUnit (system E U p).det := by
  rw [locus,evaluate] at w
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul w.1))

theorem cleared (h : IsUnit (system E U p).det) :
    locus E U p ↔
    (IsUnit (Eᵀ*fstM (values E U p)).det ∧ IsUnit ((sndM (values E U p))ᵀ*E).det) ∧
    ((fstM (values E U p))ᵀ*fstM (values E U p)=sym p.2 ∧
      (fstM (values E U p))ᵀ*std m ℂ*fstM (values E U p)=0) ∧
    ((sndM (values E U p))ᵀ*sndM (values E U p)=sym p.1 ∧
      (sndM (values E U p))ᵀ*std m ℂ*sndM (values E U p)=0) := by
  have l (d : ℂ) (v : Row m r → ℂ) : fstM (d • v)=d • fstM v := rfl
  have k (d : ℂ) (v : Row m r → ℂ) : sndM (d • v)=d • sndM v := rfl
  have q := isUnit_iff_ne_zero.mp h
  rw [locus,evaluate]
  simp only [passes,equations,scale_cramer h,l,k,zero_error _ _ q,
    Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul,det_smul,
    mul_ne_zero_iff,isUnit_iff_ne_zero]
  have t := pow_ne_zero (Fintype.card (Fin r)) q
  exact ⟨fun ⟨⟨⟨_,_,l⟩,_,b⟩,w⟩ => ⟨⟨l,b⟩,w⟩,fun ⟨⟨l,b⟩,w⟩ => ⟨⟨⟨q,t,l⟩,t,b⟩,w⟩⟩

theorem exact_locus :
    locus E U p ↔ Fit E U p (fstM (values E U p)) (sndM (values E U p)) := by
  constructor
  · intro w
    have h := active w
    obtain ⟨⟨l,b⟩,⟨a,i⟩,k,t⟩ := (cleared h).mp w
    exact ⟨h,split _,l,b,k,a,i,t⟩
  · intro f
    exact (cleared f.good).mpr ⟨⟨f.left,f.right⟩,⟨f.gramA,f.isoA⟩,f.gramB,f.isoB⟩

def Solutions (h : r ≤ m) (U : ComplexMat m) := {p : Args r // locus (incl h ℂ) U p}

def equiv (h : r ≤ m) (a : AlgebraicIndependent ℚ (flat U)) :
    Solutions h U ≃ Centre U r :=
  (Equiv.subtypeEquivRight fun _ => exact_locus).trans (correspondence h a)

theorem exact_count (h : r ≤ m) (a : AlgebraicIndependent ℚ (flat U)) :
    Nonempty (Solutions h U ≃ Fin (centreCount m r)) :=
  (centre_spec a r).map (fun e => (equiv h a).trans e)

theorem count (h : r ≤ m) (a : AlgebraicIndependent ℚ (flat U)) :
    Nat.card (Solutions h U)=centreCount m r :=
  (Nat.card_congr (equiv h a)).trans (centre_card a _)

theorem size (r : ℕ) : Fintype.card (Letter r)=2*r^2 := by
  simp [Letter,pow_two]

theorem generic (a : AlgebraicIndependent ℚ (flat U)) (d : ℕ) :
    GenericCount m d ↔ d=∑ r : Fin (m+1),
      2^(m-r.val)*Nat.card (Solutions (Nat.le_of_lt_succ r.isLt) U) := by
  simp only [count _ a,degree_central_matrices a,centre_card a]

theorem four {V : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat V)) (d : ℕ) :
    GenericCount 4 d ↔ d=80+4*Nat.card (Solutions (show 2 ≤ 4 by decide) V)+
      2*Nat.card (Solutions (show 3 ≤ 4 by decide) V)+Nat.card (Solutions le_rfl V) := by
  simp only [count _ a,rank_four_centres]

end SP03.Series.Gauge
end
