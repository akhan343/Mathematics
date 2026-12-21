module
public import SP03.LinearGeneric

/-! Generic regularity for the linear family, proved separately from
the enumeration by square roots. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix MvPolynomial
variable {m : ℕ}

theorem linear_free_sym {u : Coords m} {X : ComplexMat m} (free : freeData u)
    (c : linearCrit (matrixOf u) X) (S : ComplexMat m) :
    ∃ K, linearJac (matrixOf u) X K = symPart S := by
  have sp := c.1
  have sk : skew ((matrixOf u)ᵀ * X * std m ℂ) := by
    have eq : critical (X + matrixOf u) X := by simpa [critical,linearCrit] using c
    simpa [residual] using (polynomial_system.mp eq).2
  obtain ⟨D,hD⟩ := free (flat (S * Xᵀ * std m ℂ)ᵀ)
  have data : md D (matrixOf u) = (S * Xᵀ * std m ℂ)ᵀ := Matrix.ext fun i j => hD (i,j)
  have e : (md D (matrixOf u))ᵀ * X * std m ℂ = -S := by
    rw [data,transpose_transpose,Matrix.mul_assoc S,Matrix.mul_assoc S,
      show Xᵀ * std m ℂ * X = _ from sp,Matrix.mul_assoc,std_square,mul_neg,mul_one]
  have h := deriv_skew _ D sk
  rw [md_mul,md_mul,md_std,mul_zero,add_zero,Matrix.add_mul,
    show md D (matrixOf u)ᵀ = (md D (matrixOf u))ᵀ from rfl,e,symPart,transpose_add,transpose_neg] at h
  refine ⟨md D X,?_⟩
  change altPart X (md D X) + _ = _
  rw [deriv_alt sp,zero_add,symPart,symPart]
  apply sub_eq_zero.mp
  convert h using 1
  abel

theorem linear_free {u : Coords m} {X : ComplexMat m} (free : freeData u)
    (c : linearCrit (matrixOf u) X) : Function.Bijective (linearJac (matrixOf u) X) := by
  have sur : Function.Surjective (linearJac (matrixOf u) X) := by
    intro Y
    let H := -(X * std m ℂ * Y)
    obtain ⟨K,h⟩ := linear_free_sym free c (Yᵀ - (matrixOf u)ᵀ * H * std m ℂ)
    have e : linearJac (matrixOf u) X (H+K) = Y+Y := by
      rw [map_add,h]
      change (altPart X H + symPart _) + _ = _
      rw [show altPart X H = Y-Yᵀ from alt_of_sp c.1 Y,symPart,symPart,transpose_sub,
        transpose_transpose]
      abel
    refine ⟨(2:ℂ)⁻¹ • (H+K),?_⟩
    rw [map_smul,e,← two_smul ℂ Y, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  exact ⟨Module.End.injective_of_surjective ℂ _ sur,sur⟩

namespace Pencil
def firstEq (m : ℕ) :=
  let W := (varU m)ᵀ * varX m * varJ m
  (varX m)ᵀ * varJ m * varX m - varJ m + (W + Wᵀ)
def tangentEq (m : ℕ) :=
  let W := (varU m)ᵀ * varH m * varJ m
  (varH m)ᵀ * varJ m * varX m + (varX m)ᵀ * varJ m * varH m + (W + Wᵀ)
def test (m : ℕ) : Forms m :=
  (∑ t : Entry m, X (.inr (.inr (.inr t))) * varH m t.1 t.2) - 1
def bad (m : ℕ) : Set (Forms m) :=
  {p | (∃ i j, p = firstEq m i j) ∨ (∃ i j, p = tangentEq m i j) ∨ p = test m}

theorem eval_linear (u x h z : Coords m) :
    (∀ p ∈ bad m, atPoint u x h z p = 0) ↔
      linearCrit (matrixOf u) (matrixOf x) ∧
      linearJac (matrixOf u) (matrixOf x) (matrixOf h) = 0 ∧ (∑ t, z t * h t) = 1 := by
  let a := atPoint u x h z
  have et (M : Mat m (Forms m)) : a.mapMatrix Mᵀ = (a.mapMatrix M)ᵀ := rfl
  have eu : a.mapMatrix (varU m) = matrixOf u := by
    ext i j; simp [a,atPoint,varU,indMat,matrixOf]
  have ex : a.mapMatrix (varX m) = matrixOf x := by
    ext i j; simp [a,atPoint,varX,indMat,matrixOf]
  have eh : a.mapMatrix (varH m) = matrixOf h := by
    ext i j; simp [a,atPoint,varH,indMat,matrixOf]
  have ej : a.mapMatrix (varJ m) = std m ℂ := by
    ext i j; simp [a,atPoint,varJ]
  have ef : a.mapMatrix (firstEq m) = linearSystem (matrixOf u) (matrixOf x) := by
    simp only [firstEq,map_add,map_sub,map_mul,et,eu,ex,ej]
    rfl
  have el : a.mapMatrix (tangentEq m) = linearJac (matrixOf u) (matrixOf x) (matrixOf h) := by
    simp only [tangentEq,map_add,map_mul,et,eu,ex,eh,ej]
    rfl
  have eb : a (test m) = (∑ t, z t * h t)-1 := by simp [test,a,atPoint,varH,indMat]
  rw [← linear_system_iff,← ef,← el,← sub_eq_zero (a:=∑ t, z t*h t),← eb]
  constructor
  · intro sol
    exact ⟨Matrix.ext fun i j => sol _ (.inl ⟨i,j,rfl⟩),
      Matrix.ext fun i j => sol _ (.inr (.inl ⟨i,j,rfl⟩)),sol _ (.inr (.inr rfl))⟩
  · rintro ⟨f,l,b⟩ p (⟨i,j,rfl⟩|⟨i,j,rfl⟩|rfl)
    · exact congrArg (fun M : ComplexMat m => M i j) f
    · exact congrArg (fun M : ComplexMat m => M i j) l
    · exact b
end Pencil

theorem generic_linear_simple (m : ℕ) :
    OnOpen fun u : Coords m => ∀ X, linearCrit (matrixOf u) X →
      Function.Bijective (linearJac (matrixOf u) X) := by
  have ch := generic_projection (Pencil.bad m)
  have no : originPrime (Entry m) ∉ projection (Pencil.bad m) := by
    intro yes
    obtain ⟨u,fr,h⟩ := free_on_open ch
    obtain ⟨y,hy⟩ := h.mpr yes
    let x : Coords m := fun t => y (.inl t)
    let b : Coords m := fun t => y (.inr (.inl t))
    let z : Coords m := fun t => y (.inr (.inr t))
    have ey : y = Sum.elim x (Sum.elim b z) := by
      funext t
      rcases t with t|(t|t) <;> rfl
    rw [ey] at hy
    obtain ⟨f,l,w⟩ := (Pencil.eval_linear u x b z).mp hy
    have j := linear_free fr f
    have zero : b = 0 := matrixOf_inj (j.1 (l.trans (map_zero _).symm))
    simp [zero] at w
  refine ch.mono fun u p X c => ?_
  have inj : Function.Injective (linearJac (matrixOf u) X) := by
    rw [injective_iff_map_eq_zero]
    intro H h
    by_contra ne
    have nz : flat H ≠ 0 := fun e => ne (congrArg matrixOf e)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    change flat H i ≠ 0 at hi
    let z := fun j => if j = i then (flat H i)⁻¹ else 0
    apply no
    apply p.mp
    refine ⟨Sum.elim (flat X) (Sum.elim (flat H) z),?_⟩
    exact (Pencil.eval_linear u (flat X) (flat H) z).mpr
      ⟨c,h,by simp [z,ite_mul,inv_mul_cancel₀ hi]⟩
  exact ⟨inj,LinearMap.surjective_of_injective inj⟩

theorem generic_transverse (m : ℕ) : OnOpen fun u : Coords m =>
    Nonempty ({X // linearCrit (matrixOf u) X} ≃ Fin (2^m)) ∧
      ∀ X, linearCrit (matrixOf u) X → Function.Bijective (linearJac (matrixOf u) X) :=
  (generic_linear_count m).and (generic_linear_simple m)

end SP03
end
