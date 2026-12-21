module
public import SP03.Saturation

/-! A single Zariski open set simultaneously excludes singular critical
points and singular normal denominators at every point of the fiber. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix MvPolynomial
variable {m : ℕ}

def GoodData (U : ComplexMat m) :=
  ∀ X, critical U X →
    Function.Bijective (linOp U X) ∧ IsUnit (denom (residual U X)).det

theorem free_good {u : Coords m} (f : freeData u) : GoodData (matrixOf u) := by
  intro X c
  refine ⟨free_bijective f c,?_⟩
  obtain ⟨sp,K,⟨sk,e⟩,_⟩ := normal_iff.mp c
  rw [multiplier_extract sp e sk, show denom (-K) = denom K by simp [denom]]
  exact free_denom f sp sk e

abbrev Witness (m : ℕ) := Entry m ⊕ Entry m ⊕ Entry m
abbrev AllVar (m : ℕ) := Entry m ⊕ Witness m
abbrev Forms (m : ℕ) := MvPolynomial (AllVar m) ℂ
def indMat (v : Entry m → AllVar m) : Mat m (Forms m) :=
  of fun i j => X (v (i,j))

def varU (m : ℕ) := indMat (m:=m) .inl
def varX (m : ℕ) := indMat (m:=m) (fun t => .inr (.inl t))
def varH (m : ℕ) := indMat (m:=m) (fun t => .inr (.inr (.inl t)))
def varJ (m : ℕ) : Mat m (Forms m) := (std m ℂ).map C
def varR (m : ℕ) := (varU m - varX m)ᵀ * varX m * varJ m
def varF (m : ℕ) :=
  (varX m)ᵀ * varJ m * varX m - varJ m + (varR m + (varR m)ᵀ)
def varL (m : ℕ) :=
  let B := (varU m - varX m)ᵀ * varH m * varJ m - (varH m)ᵀ * varX m * varJ m
  (varH m)ᵀ * varJ m * varX m + (varX m)ᵀ * varJ m * varH m + (B + Bᵀ)
def varBad (m : ℕ) : Forms m :=
  (1 + varR m * varR m).det *
    ((∑ t : Entry m, X (.inr (.inr (.inr t))) * varH m t.1 t.2) - 1)

def badEquations (m : ℕ) : Set (Forms m) :=
  {p | (∃ i j, p = varF m i j) ∨ (∃ i j, p = varL m i j) ∨ p = varBad m}

def atPoint (u x h z : Coords m) : Forms m →+* ℂ :=
  eval (Sum.elim u (Sum.elim x (Sum.elim h z)))

theorem eval_bad (u x h z : Coords m) :
    (∀ p ∈ badEquations m, atPoint u x h z p = 0) ↔
      fullSystem u x = 0 ∧ linOp (matrixOf u) (matrixOf x) (matrixOf h) = 0 ∧
      (denom (residual (matrixOf u) (matrixOf x))).det * ((∑ t, z t * h t)-1) = 0 := by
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
  have er : a.mapMatrix (varR m) = residual (matrixOf u) (matrixOf x) := by
    simp only [varR,residual,map_mul,et,map_sub,eu,ex,ej]
  have ef : flat (a.mapMatrix (varF m)) = fullSystem u x := by
    simp only [varF,map_add,map_sub,map_mul,et,er,ex,ej]
    rfl
  have el : a.mapMatrix (varL m) = linOp (matrixOf u) (matrixOf x) (matrixOf h) := by
    simp only [varL,map_add,map_sub,map_mul,et,eu,ex,eh,ej]
    rfl
  have eb : a (varBad m) =
      (denom (residual (matrixOf u) (matrixOf x))).det * ((∑ t, z t * h t)-1) := by
    rw [varBad,map_mul,RingHom.map_det,map_add,map_one,map_mul,er,denom]
    simp [a,atPoint,varH,indMat]
  rw [← ef,← el,← eb]
  constructor
  · intro sol
    refine ⟨?_,?_,sol _ (.inr (.inr rfl))⟩
    · funext i
      exact sol _ (.inl ⟨i.1,i.2,rfl⟩)
    · ext i j
      exact sol _ (.inr (.inl ⟨i,j,rfl⟩))
  · rintro ⟨f,l,b⟩ p (⟨i,j,rfl⟩|⟨i,j,rfl⟩|rfl)
    · exact congrFun f (i,j)
    · exact congrArg (fun M : ComplexMat m => M i j) l
    · exact b

theorem generic_good (m : ℕ) : OnOpen fun u : Coords m => GoodData (matrixOf u) := by
  have ch := generic_projection (badEquations m)
  have no : originPrime (Entry m) ∉ projection (badEquations m) := by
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
    obtain ⟨f,l,w⟩ := (eval_bad u x b z).mp hy
    obtain ⟨j,r⟩ := free_good fr _ ((full_zero u x).mp f)
    have zero : b = 0 := matrixOf_inj (j.1 (l.trans (map_zero _).symm))
    simp [zero,r.ne_zero] at w
  refine ch.mono fun u test X c => ?_
  have prevent (H : ComplexMat m) (z : Coords m) (h : linOp (matrixOf u) X H = 0) :
      (denom (residual (matrixOf u) X)).det * ((∑ t, z t * flat H t)-1) ≠ 0 := by
    intro bad
    apply no
    apply test.mp
    refine ⟨Sum.elim (flat X) (Sum.elim (flat H) z),?_⟩
    exact (eval_bad u (flat X) (flat H) z).mpr ⟨(full_zero _ _).mpr c,h,bad⟩
  have inj : Function.Injective (linOp (matrixOf u) X) := by
    rw [injective_iff_map_eq_zero]
    intro H h
    by_contra ne
    have nz : flat H ≠ 0 := fun e => ne (congrArg matrixOf e)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    change flat H i ≠ 0 at hi
    apply prevent H (fun j => if j = i then (flat H i)⁻¹ else 0) h
    simp [ite_mul,inv_mul_cancel₀ hi]
  exact ⟨⟨inj,LinearMap.surjective_of_injective inj⟩,
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (prevent 0 0 (map_zero _)))⟩

theorem generic_regular (m : ℕ) :
    OnOpen fun u : Coords m => ∀ x, fullSystem u x = 0 → RegularAt (fullSystem u) x :=
  (generic_good m).mono fun u h x e => regular_of_surj (h _ ((full_zero u x).mp e)).1.2

def Admissible (U K : ComplexMat m) := skew K ∧ IsUnit (denom K).det ∧ quartic U K

theorem from_normal {U X K : ComplexMat m} (sp : Sp X) (sk : skew K)
    (e : U = X + std m ℂ * X * K) : critical U X := by
  rw [polynomial_system,multiplier_extract sp e sk]
  exact ⟨sp,by rw [skew,transpose_neg,show Kᵀ = _ from sk]⟩

theorem admissible_iff {U K : ComplexMat m} :
    Admissible U K ↔ skew K ∧ IsUnit (denom K).det ∧
      ∃ X, Sp X ∧ U = X + std m ℂ * X * K := by
  constructor
  · rintro ⟨s,d,q⟩
    exact ⟨s,d,_,(regular_quartic d s).mpr ⟨q,rfl⟩⟩
  · rintro ⟨s,d,X,h⟩
    exact ⟨s,d,((regular_quartic d s).mp h).1⟩

def quarticEquiv {U : ComplexMat m} (good : GoodData U) :
    {K // Admissible U K} ≃ {X // critical U X} where
  toFun k := by
    obtain ⟨s,d,q⟩ := k.property
    obtain ⟨sp,e⟩ := (regular_quartic d s).mpr ⟨q,rfl⟩
    exact ⟨_,from_normal sp s e⟩
  invFun x := by
    refine ⟨-residual U x.val,?_⟩
    obtain ⟨sp,K,⟨sk,e⟩,_⟩ := normal_iff.mp x.property
    rw [multiplier_extract sp e sk,neg_neg]
    have d := (good x.val x.property).2
    rw [multiplier_extract sp e sk,show denom (-K) = denom K by simp [denom]] at d
    exact admissible_iff.mpr ⟨sk,d,x.val,sp,e⟩
  left_inv k := by
    obtain ⟨s,d,q⟩ := k.property
    obtain ⟨sp,e⟩ := (regular_quartic d s).mpr ⟨q,rfl⟩
    apply Subtype.ext
    exact (congrArg Neg.neg (multiplier_extract sp e s)).trans (neg_neg _)
  right_inv x := by
    apply Subtype.ext
    change numerator U (-residual U x.val) * (denom (-residual U x.val))⁻¹ = x.val
    obtain ⟨sp,K,⟨sk,e⟩,_⟩ := normal_iff.mp x.property
    have d := (good x.val x.property).2
    rw [multiplier_extract sp e sk,show denom (-K) = denom K by simp [denom]] at d
    rw [multiplier_extract sp e sk,neg_neg]
    exact ((normal_reconstruction d).mp e).symm

theorem quartic_count (m : ℕ) :
    OnOpen fun u : Coords m =>
      Nonempty ({K // Admissible (matrixOf u) K} ≃ Fin (edDegree m)) := by
  refine ((generic_good m).and (generic_iff_open.mp (degree_spec m))).mono ?_
  rintro u ⟨g,⟨b⟩⟩
  exact ⟨((quarticEquiv g).trans (fullEquiv u).symm).trans b⟩

end SP03
end
