module
public import SP03.SymmetricCutProjection

/-! On the polynomial ring the product of three signed differences squares to eight times itself. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open MvPolynomial
variable {x : Params}

theorem SX (i : Entry 4) : (sign x).subst (X i) = C (sg i.1) * X i * C (sg i.2) := by
  rw [Odd.Signs.subst,aeval_X,PrimeFiber.entries,Odd.Signs.entry]
  rfl

theorem TX (i : Entry 4) : T (X i) = X (i.2,i.1) := aeval_X _ i
theorem BX (i : Entry 4) : B (X i) = C (eps i.1) * X i * C (eps i.2) := aeval_X _ i

theorem T2 (p : Pol4) : T (T p) = p := by
  have t : T.comp T = AlgHom.id ℂ _ := by
    ext i : 1
    simp only [AlgHom.comp_apply,TX,AlgHom.id_apply]
  exact DFunLike.congr_fun t p

theorem B2 (p : Pol4) : B (B p) = p := by
  have t : B.comp B = AlgHom.id ℂ _ := by
    ext i : 1
    simp only [AlgHom.comp_apply,BX,map_mul,AlgHom.id_apply]
    have c (z : ℂ) : B (C z) = C z := B.commutes z
    rw [c,c,← mul_assoc,← mul_assoc,← map_mul,eps2,map_one,one_mul,
      mul_assoc,← map_mul,eps2,map_one,mul_one]
  exact DFunLike.congr_fun t p

theorem TS (p : Pol4) : (sign x).subst (T p) = T ((sign x).subst p) := by
  have t : (sign x).subst.comp T = T.comp (sign x).subst := by
    ext i : 1
    have c (z : ℂ) : T (C z) = C z := T.commutes z
    simp only [AlgHom.comp_apply,TX,SX,map_mul,c]
    ring
  exact DFunLike.congr_fun t p

theorem BS (p : Pol4) : (sign x).subst (B p) = B ((sign x).subst p) := by
  have t : (sign x).subst.comp B = B.comp (sign x).subst := by
    ext i : 1
    have c (z : ℂ) : B (C z) = C z := B.commutes z
    have s (z : ℂ) : (sign x).subst (C z) = C z := (sign x).subst.commutes z
    simp only [AlgHom.comp_apply,BX,SX,map_mul,c,s]
    ring
  exact DFunLike.congr_fun t p

theorem TB (p : Pol4) : T (B p) = B (T p) := by
  have t : T.comp B = B.comp T := by
    ext i : 1
    have c (z : ℂ) : T (C z) = C z := T.commutes z
    simp only [AlgHom.comp_apply,TX,BX,map_mul,c]
    ring
  exact DFunLike.congr_fun t p

theorem project_twice (p : Pol4) : project x (project x p) = (8:ℂ) • project x p := by
  let r := (sign x).delta p
  let s := r - T r
  have h : (sign x).subst r = -r := by
    simp only [r,Odd.Signs.diff,map_sub,Odd.Signs.subst2,neg_sub]
  have u : (sign x).subst s = -s := by rw [show s=r-T r from rfl,map_sub,TS,h,map_neg]; abel
  have v : T s = -s := by rw [show s=r-T r from rfl,map_sub,T2,neg_sub]
  have b : project x p = s - B s := rfl
  have l : (sign x).subst (project x p) = -project x p := by
    rw [b,map_sub,BS,u,map_neg]; abel
  have m : T (project x p) = -project x p := by rw [b,map_sub,TB,v,map_neg]; abel
  have n : B (project x p) = -project x p := by rw [b,map_sub,B2,neg_sub]
  generalize project x p = q at l m n ⊢
  change (q - (sign x).subst q) - T (q - (sign x).subst q) -
    B ((q - (sign x).subst q) - T (q - (sign x).subst q)) = _
  simp only [l,map_sub,m,n,map_neg]
  rw [show (8:ℂ)=2*2*2 by norm_num,mul_smul,mul_smul]
  simp only [two_smul]
  abel

end SP03.SymmetricCut
end
