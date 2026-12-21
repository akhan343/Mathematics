module
public import SP03.WordBound
public import SP03.CentralUniversal

/-! Polynomial parametrization of the graph of the squared critical
value over the data space. All parameter polynomials have rational
coefficients. The parametrization is surjective on complex points. -/
@[expose] public section
noncomputable section
namespace SP03.Sample
open Matrix MvPolynomial
variable {m k : ℕ}

abbrev Params (m : ℕ) := (Fin (4*m) × Option (Idx m)) ⊕ Entry m
abbrev ParamPoly (m : ℕ) := MvPolynomial (Params m) ℚ
abbrev GraphPoly (m : ℕ) := MvPolynomial (Option (Entry m)) ℚ

def steps (m : ℕ) : (k : ℕ) → (Fin k → Option (Idx m) → ParamPoly m) → Mat m (ParamPoly m)
  | 0, _ => 1
  | k+1, w =>
    let A := steps m k (Fin.tail w)
    let v (i) := w 0 (some i)
    of fun i j => A i j + (w 0 none *
      (∑ a, v a * ∑ b, C (std m ℚ a b) * A b j)) * v i

def asWord (p : Params m → ℂ) (w : Fin k → Option (Idx m) → ParamPoly m) : Word m k :=
  fun l => (fun i => aeval p (w l (some i)),aeval p (w l none))

theorem steps_eval (p : Params m → ℂ) (w : Fin k → Option (Idx m) → ParamPoly m) :
    (aeval p).toRingHom.mapMatrix (steps m k w) = realize k (asWord p w) := by
  have js (a b : Idx m) : aeval p (C (std m ℚ a b)) = std m ℂ a b := by
    cases a <;> cases b <;> simp [std_blocks,Matrix.one_apply,apply_ite]
  induction k with
  | zero => rw [steps,realize,map_one]
  | succ k ih =>
    have e : Fin.tail (asWord p w) = asWord p (Fin.tail w) := rfl
    rw [steps,realize,e,← ih]
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,Matrix.of_apply,map_add,map_mul,map_sum,js,
      slide,form,asWord,Pi.add_apply,Pi.smul_apply,smul_eq_mul,col_apply,dotProduct,mulVec]

def formalX (m : ℕ) := steps m (4*m) (fun i j => X (.inl (i,j)))
def formalM (m : ℕ) : Mat m (ParamPoly m) := of fun i j => X (.inr (i,j))
def formalJ (m : ℕ) : Mat m (ParamPoly m) := of fun i j => C (std m ℚ i j)
def formalW (m : ℕ) := formalJ m * formalX m * (formalM m - (formalM m)ᵀ)

def chart (m : ℕ) : Option (Entry m) → ParamPoly m
  | none => ((formalW m)ᵀ * formalW m).trace
  | some i => (formalX m + formalW m) i.1 i.2

def point (U Z : ComplexMat m) (i : Option (Entry m)) := i.elim (value U Z) (flat U)
def pull (m : ℕ) : GraphPoly m →ₐ[ℚ] ParamPoly m := aeval (chart m)

def wordOf (p : Params m → ℂ) : Word m (4*m) :=
  fun i => (fun j => p (.inl (i,some j)),p (.inl (i,none)))

def skewOf (p : Params m → ℂ) : ComplexMat m :=
  of fun i j => p (.inr (i,j)) - p (.inr (j,i))

theorem chart_eval (p : Params m → ℂ) :
    (fun i => aeval p (chart m i)) = point
      (realize _ (wordOf p) + std m ℂ * realize _ (wordOf p) * skewOf p)
      (realize _ (wordOf p)) := by
  let φ := (aeval p : ParamPoly m →ₐ[ℚ] ℂ).toRingHom
  have x : φ.mapMatrix (formalX m) = realize _ (wordOf p) := by
    unfold formalX
    unfold φ
    rw [steps_eval]
    congr 1
    funext i
    simp [wordOf,asWord]
  have j : φ.mapMatrix (formalJ m) = std m ℂ := by
    ext a b
    cases a <;> cases b <;> simp [φ,formalJ,std_blocks,Matrix.one_apply,apply_ite]
  have l : φ.mapMatrix (formalM m-(formalM m)ᵀ) = skewOf p := by
    ext a b
    simp [φ,formalM,skewOf]
  have w : φ.mapMatrix (formalW m) = std m ℂ * realize _ (wordOf p) * skewOf p := by
    rw [formalW,map_mul,map_mul,j,x,l]
  funext i
  cases i with
  | some i =>
    exact congrArg (fun M : ComplexMat m => M i.1 i.2)
      (show φ.mapMatrix (formalX m+formalW m) = _ from (map_add _ _ _).trans (congrArg₂ (·+·) x w))
  | none =>
    change φ ((formalW m)ᵀ * formalW m).trace = value _ _
    rw [value,pairing,← sub_sub,sub_self,zero_sub,transpose_neg,neg_mul,mul_neg,neg_neg,← w]
    simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,RingHom.mapMatrix_apply,
      Matrix.map_apply,map_sum,map_mul]

theorem chart_range (m : ℕ) (q : Option (Entry m) → ℂ) :
    (∃ p : Params m → ℂ, (fun i => aeval p (chart m i)) = q) ↔
      ∃ U Z : ComplexMat m, critical U Z ∧ point U Z = q := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,_,from_normal (realize_sp _ (wordOf p))
      (K:=skewOf p) (by ext i j; simp [skewOf]) rfl,(chart_eval p).symm⟩
  · rintro ⟨U,Z,c,rfl⟩
    obtain ⟨z,S,⟨s,e⟩,_⟩ := normal_iff.mp c
    obtain ⟨w,a⟩ := word_bound z
    let p : Params m → ℂ := Sum.elim (fun l => l.2.elim (w l.1).2 (w l.1).1)
      (fun i => S i.1 i.2 / 2)
    have b : wordOf p=w := by funext i; rfl
    have f : skewOf p=S := by
      ext i j
      have k : S j i = -S i j := congrArg (fun M => M i j) s
      change S i j/2 - S j i/2 = S i j
      rw [k]
      ring
    exact ⟨p,by rw [chart_eval,b,f,a,← e]⟩

theorem pull_zero_iff (f : GraphPoly m) :
    pull m f=0 ↔ ∀ U Z : ComplexMat m, critical U Z → aeval (point U Z) f=0 := by
  constructor
  · intro v U Z c
    obtain ⟨p,h⟩ := (chart_range m _).mpr ⟨U,Z,c,rfl⟩
    rw [← h,← comp_aeval_apply,show aeval (chart m) f=0 from v,map_zero]
  · intro h
    apply map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    apply MvPolynomial.funext
    intro p
    obtain ⟨U,Z,c,e⟩ := (chart_range m _).mp ⟨p,rfl⟩
    rw [map_zero,map_zero,eval_map,← aeval_def,pull,comp_aeval_apply,← e,h U Z c]

end SP03.Sample
end
