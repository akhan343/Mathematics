module
public import SP03.TrioSingular

/-! A full-support center with a simple Gram spectrum automatically belongs to the 64-element bound. -/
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


open Polynomial in
theorem sep {u v : ℂ} (tr : u+v=K.trace) (det : u*v=K.det) (n : u≠v) :
    K.charpoly.Separable := by
  have k : K.charpoly=(Polynomial.X-C u)*(Polynomial.X-C v) := by
    rw [charpoly_fin_two,← tr,← det,map_add,map_mul]
    ring
  rw [k]
  exact separable_X_sub_C.mul separable_X_sub_C (isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr n)))

theorem different (g : AlgebraicIndependent ℚ d) (c : central (diagonal d) X)
    (h : ∀ i, Hits X i) (w : X=P*Qᵀ) (b : Eᵀ*P=1) (q : Hᵀ*Q=1)
    (f : Forces d P Q s t) (tr : u+v=(Qᵀ*Q*(Pᵀ*P)).trace) (det : u*v=(Qᵀ*Q*(Pᵀ*P)).det)
    (n : u≠v) : Slice.Four.Admissible X := by
  apply by_spectrum g c h w q _ (sep tr det n)
  by_contra z
  rw [isUnit_iff_ne_zero,not_not] at z
  have k := not_both g h w f tr det (l:=z)
  have a : central (diagonal d) Xᵀ := ⟨by simpa using c.2,by simpa using c.1⟩
  have p : Xᵀ=Q*Pᵀ := by rw [w,transpose_mul,transpose_transpose]
  have y := by_spectrum g a (tr_hits g c h) p b (isUnit_iff_ne_zero.mpr k)
    (sep (tr.trans (trace_mul_comm _ _)) (by rw [det,det_mul,det_mul,mul_comm]) n)
  exact isUnit_iff_ne_zero.mp (tr_unit w b q y) z

end Trio

end SP03.Series.Gauge.Plane
end

