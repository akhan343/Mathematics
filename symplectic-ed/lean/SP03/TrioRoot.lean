module
public import SP03.TrioInvariant

/-! Constructing an orthonormal frame using the square root of a nonsingular symmetric two by two matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}

variable {X Y : ComplexMat 3} {P Q E H : Frame 3 ℂ} {K L : Sq 2 ℂ}
variable {l : Fin 2 → ℂ}


theorem choose_sign (b : IsUnit L.det) : ∃ z : ℂ, z^2=L.det ∧ L.trace+2*z≠0 := by
  let x := rt L.det
  have t : x^2=L.det := rt_sq _
  by_cases h : L.trace+2*x=0
  · refine ⟨-x,by rw [neg_sq,t],fun k => ?_⟩
    have a : x=0 := by linear_combination (h-k)/4
    exact isUnit_iff_ne_zero.mp b (by rw [← t,a];ring)
  exact ⟨x,t,h⟩

theorem square_shift (h : z^2=L.det) :
    (L+z • (1 : Sq 2 ℂ))*(L+z • (1 : Sq 2 ℂ))=(L.trace+2*z) • L := by
  rw [det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.trace] <;>
      first | ring1 | linear_combination h

theorem orthogonalize (a : Lᵀ=L) (b : IsUnit L.det) :
    ∃ C : Sq 2 ℂ, Cᵀ*L*C=1 := by
  obtain ⟨z,t,k⟩ := choose_sign b
  let M := L+z • (1 : Sq 2 ℂ)
  let r := rt (L.trace+2*z)
  have y : Mᵀ=M := by rw [show M=_ from rfl,transpose_add,a,transpose_smul,transpose_one]
  have v : (r*r) • L=M*M := by rw [← pow_two,show r^2=_ from rt_sq _,square_shift t]
  have w : IsUnit M.det := by
    have u := congrArg Matrix.det (square_shift t).symm
    rw [det_mul,det_smul] at u
    exact isUnit_of_mul_isUnit_left (u ▸ ((isUnit_iff_ne_zero.mpr k).pow _).mul b :
      IsUnit (M.det*M.det))
  refine ⟨r • M⁻¹,?_⟩
  rw [transpose_smul,transpose_nonsing_inv,y,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    Matrix.mul_assoc,← Matrix.mul_smul,← Matrix.smul_mul,v,Matrix.mul_assoc,
    mul_nonsing_inv M w,Matrix.mul_one,nonsing_inv_mul _ w]

theorem realize_scalar (c : central (diagonal d) X) (h : ∀ i, Hits X i)
    (w : X=P*Qᵀ) (q : Hᵀ*Q=1) (b : IsUnit (Pᵀ*P).det)
    (y : Qᵀ*Q*(Pᵀ*P)=u • (1 : Sq 2 ℂ)) :
    ∃ M N, Record d X M N (fun _ => u) := by
  obtain ⟨C,t⟩ := orthogonalize (by simp) b
  have n : (P*C)ᵀ*(P*C)=1 := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᵀ,← Matrix.mul_assoc,t]
  refine ⟨_,_,realize c h w q n ?_⟩
  have v : diagonal (fun _ : Fin 2 => u)=u • (1:Sq 2 ℂ) := by
    ext i j
    by_cases e : i=j <;> simp [e]
  rw [v,w,transpose_mul,transpose_transpose]
  have s : P*(Qᵀ*Q*(Pᵀ*P))*C=P*C*(u • (1 : Sq 2 ℂ)) := by
    rw [y,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one]
  simpa only [Matrix.mul_assoc] using s

end Trio

end SP03.Series.Gauge.Plane
end

