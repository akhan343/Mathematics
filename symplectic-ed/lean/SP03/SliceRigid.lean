module
public import SP03.SliceRing

/-! Infinitesimal rigidity after removal of the continuous frame symmetry. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]

variable {J U : Mat m R} {A B : Tall m r R} {S T : Sq r R} {a : R}

theorem Solution.envelope {d₀ : Fin r → R} (x : Solution J U A B S T d₀)
    (h : a*2=1) (j : Jᵀ = -J) {d : R →+ R} (u : Leib d) (q : diff d J=0) :
    ((U-A*Bᵀ)ᵀ*diff d (A*Bᵀ)).trace=0 := by
  let W := U-A*Bᵀ
  have b : ((W*B)ᵀ*diff d A).trace=0 :=
    x.first.symm ▸ orth_variation h j u q x.isoA x.skewS
  have c : ((Wᵀ*A)ᵀ*diff d B).trace=0 :=
    x.second.symm ▸ orth_variation h j u q x.isoB x.skewT
  change (Wᵀ*_).trace=0
  rw [dmul u,dtr,Matrix.mul_add,trace_add]
  have l : (Wᵀ*(diff d A*Bᵀ)).trace=0 := by
    rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← transpose_mul,b]
  have r : (Wᵀ*(A*(diff d B)ᵀ)).trace=0 := by
    rw [← Matrix.mul_assoc,trace_mul_comm,← trace_transpose,transpose_mul,transpose_transpose,c]
  rw [l,r,zero_add]


variable {d : Fin r → R}

theorem d_one {n : R →+ R} (v : Leib n) : diff n (1 : Sq r R)=0 := by
  have t := dmul v (1 : Sq r R) (1 : Sq r R)
  rw [Matrix.one_mul,Matrix.mul_one,Matrix.one_mul] at t
  exact add_left_cancel (t.symm.trans (add_zero _).symm)

theorem Solution.fixed_frames (x : Solution J U A B S T d) {n : R →+ R}
    (h : a*2=1) (v : Leib n) (z : diff n (A*Bᵀ)=0) :
    diff n A = 0 ∧ diff n B = 0 ∧ diff n (diagonal d) = 0 := by
  let W := Aᵀ*diff n A
  have w : Wᵀ + W=0 := by
    have t := congrArg (diff n) x.norm
    rw [dmul v,dtr,d_one v] at t
    unfold W
    rw [transpose_mul,transpose_transpose,t]
  have b : diff n B = B*W := by
    have t : (A*Bᵀ)ᵀ*A = B := by
      rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,x.norm,Matrix.mul_one]
    have u := congrArg (diff n) t
    rw [dmul v,dtr,z,transpose_zero,Matrix.zero_mul,zero_add,transpose_mul,
      transpose_transpose,Matrix.mul_assoc] at u
    exact u.symm
  have k : Wᵀ * diagonal d + diagonal d * W = diff n (diagonal d) := by
    have t := congrArg (diff n) x.gram
    rw [dmul v,dtr,b,transpose_mul,Matrix.mul_assoc,x.gram,← Matrix.mul_assoc Bᵀ,
      x.gram] at t
    exact t
  have g : W=0 := by
    ext i j
    rw [Matrix.zero_apply]
    by_cases e : i=j
    · subst j
      apply twice h
      exact eq_neg_iff_add_eq_zero.mpr (congrArg (fun M => M i i) w)
    have t := congrArg (fun M => M i j) k
    change (Wᵀ * diagonal d + diagonal d * W) i j = n (diagonal d i j) at t
    rw [eq_neg_iff_add_eq_zero.mpr w,Matrix.add_apply,mul_diagonal,diagonal_mul,
      diagonal_apply_ne _ e,map_zero,Matrix.neg_apply,neg_mul,add_comm,← sub_eq_add_neg,
      mul_comm (W i j),← sub_mul] at t
    exact (x.sep i j e).mul_left_cancel (t.trans (mul_zero _).symm)
  rw [g,Matrix.mul_zero] at b
  rw [g,transpose_zero,Matrix.zero_mul,Matrix.mul_zero,zero_add] at k
  refine ⟨?_,b,k.symm⟩
  rw [dmul v,dtr,b,transpose_zero,Matrix.mul_zero,add_zero] at z
  have t := congrArg (fun M => M*B*(diagonal d)⁻¹) z
  rw [Matrix.mul_assoc (diff n A) Bᵀ,x.gram,Matrix.mul_assoc,mul_nonsing_inv _ x.reg,
    Matrix.mul_one,Matrix.zero_mul,Matrix.zero_mul] at t
  exact t

theorem Solution.left (x : Solution J U A B S T d) :
    (B*(diagonal d)⁻¹)ᵀ*B=1 := by
  rw [transpose_mul,Matrix.mul_assoc,x.gram,transpose_nonsing_inv,diagonal_transpose,
    nonsing_inv_mul _ x.reg]

theorem rigid_product {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U))
    {A B : Tall m r Jet} {S T : Sq r Jet} {e : Fin r → Jet}
    (x : Solution ((std m ℂ).map liftC) (U.map liftC) A B S T e) :
    diff eps (A*Bᵀ) = 0 := by
  apply Matrix.ext
  intro i j
  obtain ⟨d,f⟩ := independent_free a (flat (single i j 1))
  have k : md d U = single i j 1 := Matrix.ext fun i j => f (i,j)
  have t := reciprocity (prolong_rule d) eps_rule (commute d) (lifted U)
    (x.envelope half skew_J (prolong_rule d)
      (by rw [prolonged,md_std,Matrix.map_zero liftC (map_zero liftC)]))
    (x.envelope half skew_J eps_rule (lifted _))
  rw [prolonged,k,map_single,map_one,transpose_single,trace_single_mul,one_smul] at t
  exact t


theorem rigid_all {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U))
    {A B : Tall m r Jet} {S T : Sq r Jet} {e : Fin r → Jet}
    (x : Solution ((std m ℂ).map liftC) (U.map liftC) A B S T e) :
    diff eps A=0 ∧ diff eps B=0 ∧ diff eps (diagonal e)=0 ∧ diff eps S=0 ∧ diff eps T=0 := by
  have z := rigid_product a x
  obtain ⟨u,v,k⟩ := x.fixed_frames half eps_rule z
  have w : diff eps (U.map liftC-A*Bᵀ)=0 := by rw [dsub,lifted,z,sub_zero]
  exact ⟨u,v,k,fix_multiplier eps_rule square_J x.norm x.first w (lifted _) v u,
    fix_multiplier eps_rule square_J x.left x.second (by rw [dtr,w,transpose_zero]) (lifted _) u v⟩

end SP03.Series.Gauge.Slice
end
