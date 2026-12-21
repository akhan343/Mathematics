module
public import SP03.SingularPencil

/-! Calculations in the simultaneous centralizer, including the zero
plane. The choice at zero is forced. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Pencil
variable {m : ℕ} {V Z A B R : ComplexMat m} {d : Fin m → ℂ}

def op (V : ComplexMat m) := -(std m ℂ * gram V)
def SelfAdj {K : Type} [Field K] (A : Mat m K) := Aᵀ * std m K = std m K * A
def IsRoot (V B : ComplexMat m) := SelfAdj B ∧ B * B = op V

structure Frame (V R : ComplexMat m) (d : Fin m → ℂ) : Prop where
  unit : IsUnit R.det
  sp : Sp R
  inj : Function.Injective d
  acts : op V * R = R * paired d

theorem frame_exists (s : SplitResidual V) : ∃ R d, Frame V R d := by
  obtain ⟨R,d,i,b,g⟩ := s
  have l : (-(std m ℂ * Rᵀ * std m ℂ))*R = 1 := by
    rw [neg_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Rᵀ,
      show Rᵀ * std m ℂ * R = _ from b,std_square,neg_neg]
  refine ⟨R,d,Matrix.isUnit_det_of_left_inverse l,b,i,?_⟩
  have eq : Rᵀ * gram V * R = jd d := by simpa [gram,Matrix.mul_assoc] using g
  rw [op,neg_mul,← show R * std m ℂ * Rᵀ = _ from sp_reverse b]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Rᵀ,eq,jd,
    Matrix.mul_assoc,← Matrix.mul_assoc (std m ℂ),std_square]
  simp

theorem Frame.diag (s : Frame V R d) (sa : SelfAdj A)
    (c : A * op V = op V * A) :
    ∃ w, A * R = R * paired w := by
  have r := (Matrix.isUnit_iff_isUnit_det R).mpr s.unit
  let T := R⁻¹
  let L := T*A*R
  have rt : R*T = 1 := mul_nonsing_inv _ s.unit
  have tr : T*R = 1 := nonsing_inv_mul _ s.unit
  have jt : std m ℂ * T = Rᵀ * std m ℂ :=
    r.mul_right_cancel (by rw [Matrix.mul_assoc,tr,mul_one]; exact s.sp.symm)
  have tj : Tᵀ * std m ℂ = std m ℂ * R := by simpa using congrArg Matrix.transpose jt
  have sb : Lᵀ * std m ℂ = std m ℂ * L := by
    unfold L
    rw [transpose_mul,transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,tj,
      ← Matrix.mul_assoc Aᵀ,show Aᵀ * std m ℂ = _ from sa,← Matrix.mul_assoc,← Matrix.mul_assoc,← jt]
    simp only [Matrix.mul_assoc]
  have p : T * op V * R = paired d := by rw [Matrix.mul_assoc,s.acts,← Matrix.mul_assoc,tr,one_mul]
  have cb : L * paired d = paired d * L := by
    unfold L
    rw [← p]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc R T,rt,one_mul,
      ← Matrix.mul_assoc A (op V),c]
  obtain ⟨w,h⟩ := self_central d s.inj L sb cb
  exact ⟨w,by rw [← h]; simp only [L,← Matrix.mul_assoc,rt,one_mul]⟩

theorem pair_apply (w : Fin m → ℂ) (R : ComplexMat m) (i j : Idx m) :
    (R * paired w) i j = R i j * w (halfIdx j) := by rw [paired_diag,mul_diagonal]

theorem pair_mul (w v : Fin m → ℂ) : paired w * paired v = paired (fun i => w i * v i) := by
  rw [paired_diag,paired_diag,paired_diag,diagonal_mul_diagonal]

theorem pair_ext {w v : Fin m → ℂ} (h : paired w = paired v) : w = v := by
  funext i
  rw [paired_diag,paired_diag] at h
  simpa [halfIdx] using congrArg (fun M => M (.inl i) (.inl i)) h

theorem Frame.codes (s : Frame V R d) (b : IsRoot V B) :
    ∃ w, B*R = R*paired w ∧ ∀ i, w i * w i = d i := by
  obtain ⟨w,k⟩ := s.diag b.1 (by rw [← b.2,Matrix.mul_assoc])
  have e := congrArg (fun M => M*R) b.2
  rw [Matrix.mul_assoc,k,← Matrix.mul_assoc,k,Matrix.mul_assoc,pair_mul,s.acts] at e
  exact ⟨w,k,congrFun (pair_ext (((Matrix.isUnit_iff_isUnit_det _).mpr s.unit).mul_left_cancel e))⟩

theorem Frame.nil_zero (s : Frame V R d) (sa : SelfAdj A)
    (c : A * op V = op V * A) (nil : A*A = 0) : A = 0 := by
  obtain ⟨w,k⟩ := s.diag sa c
  have r := (Matrix.isUnit_iff_isUnit_det _).mpr s.unit
  have e := congrArg (fun M => M*R) nil
  rw [Matrix.mul_assoc,k,← Matrix.mul_assoc,k,Matrix.mul_assoc,pair_mul,zero_mul,
    ← Matrix.mul_zero R] at e
  have z : paired (fun i : Fin m => (0:ℂ)) = 0 := by simp [paired_diag]
  have t := pair_ext ((r.mul_left_cancel e).trans z.symm)
  have u : w = fun _ => 0 := funext fun i => mul_self_eq_zero.mp (congrFun t i)
  exact r.mul_right_cancel (by rw [k,u,z,zero_mul,mul_zero])

theorem marks_kernel (h : V * Zᵀ = 0) : op V * Zᵀ = 0 := by
  simp [op,gram,Matrix.mul_assoc,h]

theorem Frame.zero_index (s : Frame V R d) (h : V * Zᵀ = 0) (n : Z ≠ 0) :
    ∃ i j : Idx m, d (halfIdx i) = 0 ∧ (R⁻¹*Zᵀ) i j ≠ 0 := by
  have e := mul_nonsing_inv_cancel_left R Zᵀ s.unit
  have k : paired d * (R⁻¹ * Zᵀ) = 0 := by
    apply ((Matrix.isUnit_iff_isUnit_det _).mpr s.unit).mul_left_cancel
    rw [← Matrix.mul_assoc,← s.acts,Matrix.mul_assoc,e,marks_kernel h,mul_zero]
  obtain ⟨i,j,p⟩ : ∃ i j, (R⁻¹ * Zᵀ) i j ≠ 0 := by
    by_contra! b
    rw [show R⁻¹ * Zᵀ = 0 from Matrix.ext b,mul_zero] at e
    exact n (by simpa using congrArg Matrix.transpose e.symm)
  have l := congrArg (fun M => M i j) k
  rw [paired_diag,diagonal_mul,Matrix.zero_apply] at l
  exact ⟨i,j,(mul_eq_zero.mp l).resolve_right p,p⟩

theorem Frame.rigid (s : Frame V R d) (h : V*Zᵀ = 0) (n : Z ≠ 0)
    (b : IsRoot V B) (sa : SelfAdj A) (t : A*B+B*A = 0)
    (z : Z*std m ℂ*A = 0) : A = 0 := by
  have anti := eq_neg_of_add_eq_zero_left t
  have c : A * op V = op V * A := by
    rw [← b.2,← Matrix.mul_assoc,anti,neg_mul,Matrix.mul_assoc,anti,mul_neg,neg_neg,Matrix.mul_assoc]
  obtain ⟨u,f⟩ := s.diag sa c
  obtain ⟨v,g,l⟩ := s.codes b
  have r := (Matrix.isUnit_iff_isUnit_det _).mpr s.unit
  have ab : A * B = B * A := by
    apply r.mul_right_cancel
    rw [Matrix.mul_assoc,Matrix.mul_assoc,f,g,← Matrix.mul_assoc,← Matrix.mul_assoc,f,g,
      Matrix.mul_assoc,Matrix.mul_assoc,pair_mul,pair_mul]
    simp [mul_comm]
  have ab0 : A*B = 0 := by
    rw [← ab] at t
    exact Matrix.ext fun i j => add_self_eq_zero.mp (congrArg (fun M => M i j) t)
  have av : ∀ i, u i * v i = 0 := by
    have e := congrArg (fun M => M * R) ab0
    rw [Matrix.mul_assoc,g,← Matrix.mul_assoc,f,Matrix.mul_assoc,pair_mul,zero_mul,← Matrix.mul_zero R] at e
    exact congrFun (pair_ext ((r.mul_left_cancel e).trans
      (show (0:ComplexMat m) = paired (fun _ => 0) by simp [paired_diag])))
  have az : A * Zᵀ = 0 := by
    rw [Matrix.mul_assoc,← show Aᵀ * std m ℂ = _ from sa,← Matrix.mul_assoc] at z
    have y := congrArg (fun M => M * std m ℂ) z
    have e : Z * Aᵀ = 0 := by simpa [Matrix.mul_assoc] using y
    simpa using congrArg Matrix.transpose e
  obtain ⟨i,j,q,p⟩ := s.zero_index h n
  have e : paired u * (R⁻¹*Zᵀ) = 0 := by
    apply r.mul_left_cancel
    rw [← Matrix.mul_assoc,← f,Matrix.mul_assoc,mul_nonsing_inv_cancel_left _ _ s.unit,az,mul_zero]
  have e' := congrArg (fun M => M i j) e
  rw [paired_diag,diagonal_mul,Matrix.zero_apply] at e'
  have uz (k) : u k = 0 := by
    rcases mul_eq_zero.mp (av k) with k0|k0
    · exact k0
    · have d0 : d k = 0 := by rw [← l,k0,zero_mul]
      rw [s.inj (d0.trans q.symm)]
      exact (mul_eq_zero.mp e').resolve_right p
  exact r.mul_right_cancel (by simp [f,paired_diag,uz])

theorem Frame.of_codes (s : Frame V R d) {w : Fin m → ℂ}
    (p : ∀ i, w i * w i = d i) (a : B*R = R*paired w) : IsRoot V B := by
  have u := (Matrix.isUnit_iff_isUnit_det _).mpr s.unit
  constructor
  · have t := congrArg Matrix.transpose a
    have l : (paired w)ᵀ = paired w := by simp [paired_diag]
    rw [transpose_mul,transpose_mul,l] at t
    apply u.mul_right_cancel
    apply (transpose_unit s.unit).mul_left_cancel
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,t,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_assoc (paired w) Rᵀ,Matrix.mul_assoc (paired w) Rᵀ]
    have j := s.sp
    unfold Sp at j
    simp only [Matrix.mul_assoc] at j ⊢
    rw [j,a,← Matrix.mul_assoc (std m ℂ),← Matrix.mul_assoc Rᵀ,j]
    exact (jd_commute w).symm
  · apply u.mul_right_cancel
    rw [Matrix.mul_assoc,a,← Matrix.mul_assoc,a,Matrix.mul_assoc,pair_mul,funext p,s.acts]

theorem Frame.root_count (s : Frame V R d) (h : V * Zᵀ = 0) (n : Z ≠ 0) :
    Nonempty ({B // IsRoot V B} ≃ Fin (2^(m-1))) := by
  classical
  obtain ⟨i,_,q,_⟩ := s.zero_index h n
  let k := halfIdx i
  choose v hv using fun j => IsAlgClosed.exists_pow_nat_eq (d j) (n:=2) (by decide)
  let code (b : {j : Fin m // j ≠ k} → Bool) (j : Fin m) : ℂ :=
    if t : j ≠ k then if b ⟨j,t⟩ then v j else -v j else 0
  have sq (b j) : code b j * code b j = d j := by
    by_cases t : j ≠ k
    · simp only [code,dite_eq_left t]
      split <;> simp [← pow_two,hv]
    · rw [show j = k from not_ne_iff.mp t]
      simp [code,k,q]
  let f (b : {j : Fin m // j ≠ k} → Bool) : {B // IsRoot V B} :=
    ⟨R*paired (code b)*R⁻¹,s.of_codes (sq b) (nonsing_inv_mul_cancel_right _ _ s.unit)⟩
  have action (b) : (f b).val * R = R * paired (code b) := nonsing_inv_mul_cancel_right _ _ s.unit
  have r := (Matrix.isUnit_iff_isUnit_det _).mpr s.unit
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      have k' := pair_ext (r.mul_left_cancel ((action a).symm.trans (by rw [e,action])))
      funext j
      have l := congrFun k' j.val
      have nz : v j.val ≠ 0 := by
        intro g
        exact j.property (s.inj ((hv j.val).symm.trans (by rw [g,zero_pow (by decide)]; exact q.symm)))
      have ne : v j.val ≠ -v j.val := fun g => nz (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp g))
      simp only [code,dite_eq_left j.property] at l
      cases aa : a j <;> cases bb : b j <;> try rfl
      · simp only [aa,bb,Bool.false_eq_true,ite_false,ite_true] at l
        exact (ne l.symm).elim
      · simp only [aa,bb,Bool.false_eq_true,ite_false,ite_true] at l
        exact (ne l).elim
    · intro B
      obtain ⟨w,g,t⟩ := s.codes B.property
      let b : {j : Fin m // j ≠ k} → Bool := fun j => decide (w j.val = v j.val)
      have e : code b = w := by
        funext j
        by_cases l : j ≠ k
        · have p : w j = v j ∨ w j = -v j :=
            sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [pow_two,t,hv])
          simp only [code,dite_eq_left l,b,decide_eq_true_eq]
          split <;> grind
        · have x : d j = 0 := by rw [not_ne_iff.mp l]; exact q
          have y : w j = 0 := mul_self_eq_zero.mp ((t j).trans x)
          rw [y]
          simp [code,not_ne_iff.mp l]
      exact ⟨b,Subtype.ext (r.mul_right_cancel (by rw [action,e,g]))⟩
  refine ⟨(Equiv.ofBijective f bij).symm.trans (Fintype.equivFinOfCardEq ?_)⟩
  simp [Fintype.card_subtype_compl]

end SP03.Series
end
