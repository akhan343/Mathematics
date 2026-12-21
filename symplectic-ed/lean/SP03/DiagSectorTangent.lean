module
public import SP03.DiagSectorLoewy

/-! A nonzero tangent vector at each singular point yields a residue-field derivation. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.Diagonal
open Matrix Matching Census PrimeLift PrimeFiber Module
variable {d : I₄ → ℂ} {n : ℕ}

open Series.Gauge MvPolynomial

abbrev Singular (d : I₄ → ℂ) := {Y : Fiber d // ¬ Good d Y.val}

theorem singular_card (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    Nat.card (Singular d) = 32 * (defect d - jets d 1) := by
  classical
  let P := fun Y : Fiber d => Good d Y.val
  let e : {Y : Fiber d // P Y} ≃ Reg d :=
    ⟨fun Y => ⟨Y.val.val,Y.property⟩,fun Z => ⟨⟨Z.val,Z.property.1⟩,Z.property⟩,
     fun _ => rfl,fun _ => rfl⟩
  have t := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum,Nat.card_congr e,singular_count v f] at t
  exact Nat.add_left_cancel t

def residue : Jet →+* ℂ where
  toFun x := x.fst
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl

theorem direction (Y : Singular d) :
    ∃ H : M, linOp (diagonal d) Y.val.val H=0 ∧ ∃ i j, H i j ≠ 0 := by
  have k : ¬ Function.Injective (linOp (diagonal d) Y.val.val) :=
    fun z => Y.property ⟨Y.val.property,z⟩
  rw [injective_iff_map_eq_zero] at k
  push Not at k
  obtain ⟨H,t,h⟩ := k
  refine ⟨H,t,?_⟩
  by_contra! z
  exact h (Matrix.ext z)

theorem infinitesimal (Y : Singular d) :
    ∃ u : A d →+* Jet, (∀ x, (u x).fst=value Y.val x) ∧
        (∀ z, u (alg d z)=liftC z) ∧ ∃ x, (u x).snd≠0 := by
  obtain ⟨H,h,i,j,n⟩ := direction Y
  let B := Asym.moveJet Y.val.val H
  let p := eval₂Hom liftC (PrimeFiber.entries B)
  have e : ideal (diagonal d) ≤ RingHom.ker p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change p.mapMatrix (eqs (constMat (diagonal d)) (PrimeFiber.generic 4 ℂ)) k.1 k.2 = 0
    rw [eqs_map]
    unfold p
    rw [sub_generic,sub_const]
    have a : eqs (liftC.mapMatrix (diagonal d)) B=0 :=
      (Asym.jets (Asym.zero_iff.mp Y.val.property)).mpr h
    rw [a]
    rfl
  let u := Ideal.Quotient.lift _ p (fun _ k => e k)
  have c (z : ℂ) : u (alg d z)=liftC z := eval₂Hom_C _ _ _
  have w (i j : I₄) : u (coord d i j)=B i j := eval₂Hom_X' _ _ (i,j)
  have t : residue.comp u = (value Y.val).toRingHom := by
    apply agree
    · intro z
      change (u (alg d z)).fst=value Y.val (alg d z)
      rw [c,(show value Y.val (alg d z)=z from (value Y.val).commutes z)]
      rfl
    intro i j
    change (u (coord d i j)).fst=value Y.val (coord d i j)
    rw [w,value_coord]
    change Y.val.val i j + (0:ℂ)*H i j=_
    simp
  refine ⟨u,fun x => DFunLike.congr_fun t x,c,coord d i j,?_⟩
  rw [w]
  change (0:ℂ)+(0*0+1*H i j)≠0
  simpa using n

theorem derivation_at (Y : Singular d) :
    ∃ L : A d →ₗ[ℂ] ℂ, (∀ x y, L (x*y)=value Y.val x * L y + L x * value Y.val y) ∧
      ∃ z, value Y.val z=0 ∧ L z=1 := by
  obtain ⟨u,p,c,x,h⟩ := infinitesimal Y
  let L : A d →ₗ[ℂ] ℂ := {
    toFun := fun x => (u x).snd
    map_add' := fun x y => by rw [map_add]; rfl
    map_smul' := fun z x => by
      change (u (z • x)).snd=z * (u x).snd
      rw [Algebra.smul_def z (x : A d)]
      change (u (alg d z*x)).snd=_
      rw [map_mul,c]
      change z*(u x).snd + (0:ℂ)*(u x).fst=_
      simp }
  have h' : L x ≠ 0 := h
  refine ⟨L,?_, (L x)⁻¹ • (x - alg d (value Y.val x)),?_,?_⟩
  · intro a b
    change (u (a*b)).snd=_
    rw [map_mul,← p,← p]
    rfl
  · rw [map_smul,map_sub,(show value Y.val (alg d (value Y.val x))=value Y.val x from
      (value Y.val).commutes _),sub_self,smul_zero]
  have w (z : ℂ) : L (alg d z)=0 := by
    change (u (alg d z)).snd=0
    rw [c]; rfl
  rw [map_smul,map_sub,w,sub_zero,smul_eq_mul,inv_mul_cancel₀ h']

end SP03.Triple.FourSplit.Diagonal
end
