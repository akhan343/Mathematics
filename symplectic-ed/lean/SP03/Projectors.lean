module
public import SP03.OrdinarySpectrum

/-! Symmetric projections of rank one commuting with a simple symmetric
matrix. Orthogonality here is with respect to the bilinear form. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {G R P : ComplexMat m} {d v : Idx m → ℂ}

def Projection (G P : ComplexMat m) :=
  Pᵀ = P ∧ P*P = P ∧ P*G = G*P ∧ P.rank = 1

theorem diagonal_commutant (hd : Function.Injective d)
    (h : P * diagonal d = diagonal d * P) : P = diagonal fun i => P i i := by
  ext i j
  by_cases e : i=j
  · simp [e]
  have t := congrArg (fun M => M i j) h
  rw [mul_diagonal,diagonal_mul,_root_.mul_comm] at t
  rw [diagonal_apply_ne _ e]
  by_contra ne
  exact e (hd (mul_right_cancel₀ ne t.symm))

theorem transpose_unit (u : IsUnit R.det) : IsUnit Rᵀ := by
  rwa [Matrix.isUnit_iff_isUnit_det,det_transpose]

theorem moves (u : IsUnit R.det) (hd : Function.Injective d)
    (b : G*R = R*diagonal d) (h : P*G = G*P) :
    ∃ v, P*R = R*diagonal v := by
  have k : R⁻¹*G = diagonal d*R⁻¹ := by
    apply ((Matrix.isUnit_iff_isUnit_det _).mpr u).mul_right_cancel
    rw [Matrix.mul_assoc,b,nonsing_inv_mul_cancel_left _ _ u,nonsing_inv_mul_cancel_right _ _ u]
  have t : (R⁻¹ * (P*R))*diagonal d = diagonal d*(R⁻¹ * (P*R)) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← b,← Matrix.mul_assoc P,h,
      Matrix.mul_assoc G,← Matrix.mul_assoc, k,Matrix.mul_assoc]
  exact ⟨_,by rw [← diagonal_commutant hd t,mul_nonsing_inv_cancel_left _ _ u]⟩

theorem diagonal_action (u : IsUnit R.det) (hd : Function.Injective d)
    (b : G*R = R*diagonal d) (s : Gᵀ = G) (a : P*R = R*diagonal v) :
    Pᵀ = P ∧ P*G = G*P := by
  have r := (Matrix.isUnit_iff_isUnit_det _).mpr u
  have t := congrArg Matrix.transpose b
  rw [transpose_mul,transpose_mul,s,diagonal_transpose] at t
  have k : (Rᵀ*R)*diagonal d = diagonal d*(Rᵀ*R) := by
    rw [Matrix.mul_assoc,← b,← Matrix.mul_assoc,t,Matrix.mul_assoc]
  have l : (Rᵀ*R)*diagonal v = diagonal v*(Rᵀ*R) := by
    rw [diagonal_commutant hd k,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp [mul_comm]
  constructor
  · have e := congrArg Matrix.transpose a
    rw [transpose_mul,transpose_mul,diagonal_transpose] at e
    apply r.mul_right_cancel
    apply (transpose_unit u).mul_left_cancel
    rw [← Matrix.mul_assoc,e,Matrix.mul_assoc,← l,a,Matrix.mul_assoc]
  · apply r.mul_right_cancel
    rw [Matrix.mul_assoc,Matrix.mul_assoc,b,a,← Matrix.mul_assoc,← Matrix.mul_assoc,a,b,
      Matrix.mul_assoc,Matrix.mul_assoc,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp [mul_comm]

def selector (i : Idx m) : Idx m → ℂ := fun j => if j = i then 1 else 0

theorem selector_iff (v : Idx m → ℂ) :
    (diagonal v * diagonal v = diagonal v ∧ (diagonal v).rank = 1) ↔
      ∃ i, v = selector i := by
  classical
  rw [rank_diagonal,diagonal_mul_diagonal,Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨h,i,k⟩
    refine ⟨i.val,?_⟩
    funext j
    by_cases e : j = i.val
    · subst j
      have g := congrArg (fun M => M i.val i.val) h
      simp only [diagonal_apply_eq] at g
      simp only [selector,ite_true]
      exact mul_left_cancel₀ i.property (g.trans (mul_one _).symm)
    · rw [selector,ite_eq_right e]
      exact by_contra fun n => e (congrArg Subtype.val (k ⟨j,n⟩))
  · rintro ⟨i,rfl⟩
    refine ⟨?_,⟨⟨i,by simp [selector]⟩,?_⟩⟩
    · congr 1
      funext j
      by_cases h : j = i <;> simp [selector,h]
    · intro j
      apply Subtype.ext
      by_contra h
      exact j.property (by simp [selector,h])

theorem projection_iff (u : IsUnit R.det) (hd : Function.Injective d)
    (b : G*R = R*diagonal d) (s : Gᵀ = G) :
    Projection G P ↔ ∃ i, P*R = R*diagonal (selector i) := by
  have r := (Matrix.isUnit_iff_isUnit_det _).mpr u
  have t (v) (a : P*R = R*diagonal v) :
      (P*P = P ∧ P.rank = 1) ↔ ∃ i, v = selector i := by
    rw [← selector_iff]
    have e : P.rank = (diagonal v).rank := by
      rw [← rank_mul_eq_left_of_isUnit_det R P u,a,rank_mul_eq_right_of_isUnit_det R _ u]
    rw [e]
    apply and_congr_left
    intro _
    have f : P*P*R = R*(diagonal v * diagonal v) := by
      rw [Matrix.mul_assoc,a,← Matrix.mul_assoc,a,Matrix.mul_assoc]
    exact ⟨fun h => r.mul_left_cancel (by rw [← f,h,a]),
      fun h => r.mul_right_cancel (by rw [f,h,a])⟩
  constructor
  · rintro ⟨_,p,c,l⟩
    obtain ⟨v,a⟩ := moves u hd b c
    obtain ⟨i,rfl⟩ := (t v a).mp ⟨p,l⟩
    exact ⟨i,a⟩
  · rintro ⟨i,h⟩
    obtain ⟨sym,com⟩ := diagonal_action u hd b s h
    obtain ⟨idp,rk⟩ := (t _ h).mpr ⟨i,rfl⟩
    exact ⟨sym,idp,com,rk⟩

theorem projections (s : Gᵀ = G) (h : G.charpoly.Separable) :
    Nonempty ({P // Projection G P} ≃ Idx m) := by
  obtain ⟨R,d,u,hd,b⟩ := spectral_basis h
  let f (i : Idx m) := R*diagonal (selector i)*R⁻¹
  have k (i : Idx m) : f i * R = R*diagonal (selector i) :=
    nonsing_inv_mul_cancel_right _ _ u
  let g (i : Idx m) : {P // Projection G P} :=
    ⟨f i,(projection_iff u hd b s).mpr ⟨i,k i⟩⟩
  have r := (Matrix.isUnit_iff_isUnit_det _).mpr u
  refine ⟨(Equiv.ofBijective g ⟨?_,?_⟩).symm⟩
  · intro i j eq
    have e : f i = f j := congrArg Subtype.val eq
    have l := r.mul_left_cancel ((k i).symm.trans (by rw [e,k]))
    by_contra ne
    simpa [selector,ne] using congrArg (fun M => M i i) l
  · intro P
    obtain ⟨i,t⟩ := (projection_iff u hd b s).mp P.property
    exact ⟨i,Subtype.ext (r.mul_right_cancel ((k i).trans t.symm))⟩

end SP03.Series
end
