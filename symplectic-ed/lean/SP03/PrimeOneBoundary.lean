module
public import SP03.PrimeCompleteness
public import SP03.Central
public import SP03.OnePolynomial

/-! The nonsplit test fiber in rank one. Four elementary incidence
identities suffice to exclude the entire projective boundary. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber.One
open Matrix PrimeLift RankOne
variable {K : Type} [Field K]

variable {R : Type} [CommRing R]

def datum (R : Type) [CommRing R] : Mat 1 R := single l l 1

def volume (Y : Mat 1 R) := Y l l * Y r r - Y l r * Y r l

def balance (U : Mat 1 R) (t : R) (Y : Mat 1 R) :=
  (t*U l l - Y l l)*Y l l + (t*U r l - Y r l)*Y r l -
  ((t*U l r - Y l r)*Y l r + (t*U r r - Y r r)*Y r r)

def twist (U Y : Mat 1 R) :=
  U l l * Y l r + U r l * Y r r - U l r * Y l l - U r r * Y r l

theorem four_entries (U Y : Mat 1 R) :
    eqs U Y l l = -2*((U l l-Y l l)*Y l r+(U r l-Y r l)*Y r r) ∧
    eqs U Y r r = 2*((U l r-Y l r)*Y l l+(U r r-Y r r)*Y r l) ∧
    eqs U Y l r = volume Y - 1 + balance U 1 Y ∧
    eqs U Y r l = -(volume Y - 1) + balance U 1 Y := by
  simp [eqs,volume,balance,l,r,Matrix.J,Matrix.mul_apply]
  ring_nf
  trivial

theorem constraints (h : (2 : K) ≠ 0) {U Y : Mat 1 K} (e : eqs U Y = 0) :
    volume Y = 1 ∧ balance U 1 Y = 0 ∧ twist U Y = 0 ∧
      (U l r-Y l r)*Y l l+(U r r-Y r r)*Y r l = 0 := by
  obtain ⟨a,b,c,d⟩ := four_entries U Y
  rw [e,Matrix.zero_apply] at a b c d
  have t := (mul_eq_zero.mp b.symm).resolve_left h
  have s := (mul_eq_zero.mp a.symm).resolve_left (neg_ne_zero.mpr h)
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp (show 2*(volume Y-1)=0 by
    linear_combination d-c)).resolve_left h),?_,?_,t⟩
  · exact (mul_eq_zero.mp (show 2*balance U 1 Y=0 by linear_combination -c-d)).resolve_left h
  · unfold twist
    linear_combination s-t

theorem complex_eqs {U Y : ComplexMat 1} (c : critical U Y) : eqs U Y=0 :=
  congrArg matrixOf ((full_zero (flat U) (flat Y)).mpr c)

def variablesU := (embed 1).mapMatrix (universal 1)
def variablesZ := formalZ 1
def q₁ := volume variablesZ - scaleVar 1 ^ 2
def q₂ := balance variablesU (scaleVar 1) variablesZ
def q₃ := twist variablesU variablesZ
def q₄ := twist variablesUᵀ variablesZᵀ

theorem read (U : Mat 1 R) (t : R) (Y : Mat 1 R) :
    test q₁ U t Y = volume Y - t^2 ∧
    test q₂ U t Y = balance U t Y ∧
    test q₃ U t Y = twist U Y ∧ test q₄ U t Y = twist Uᵀ Yᵀ := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) (point U t Y)
  have f (i j) : φ (variablesU i j) = U i j := by
    change φ (embed 1 (MvPolynomial.X (i,j))) = _
    rw [embed,MvPolynomial.eval₂Hom_X',show φ = _ from rfl,MvPolynomial.eval₂Hom_X']
    rfl
  have g (i j) : φ (variablesZ i j) = Y i j :=
    MvPolynomial.eval₂Hom_X' _ (point U t Y) (.inr (some (i,j)))
  have z : φ (scaleVar 1) = t := MvPolynomial.eval₂Hom_X' _ (point U t Y) (.inr none)
  change φ q₁=_ ∧ φ q₂=_ ∧ φ q₃=_ ∧ φ q₄=_
  simp only [q₁,q₂,q₃,q₄,volume,balance,twist,transpose_apply,map_mul,map_pow,map_add,
    map_sub,f,g,z,and_self]

theorem four_valid : Valid q₁ ∧ Valid q₂ ∧ Valid q₃ ∧ Valid q₄ := by
  have all (U Y : ComplexMat 1) (e : critical U Y) (t : ℂ) :
      test q₁ U t (t • Y) = 0 ∧ test q₂ U t (t • Y) = 0 ∧
      test q₃ U t (t • Y) = 0 ∧ test q₄ U t (t • Y) = 0 := by
    obtain ⟨a,b,c,d⟩ := read U t (t • Y)
    obtain ⟨v,o,z,_⟩ := constraints (by norm_num) (complex_eqs e)
    have w := (constraints (by norm_num) (complex_eqs (Series.transpose_branch e))).2.2.1
    rw [a,b,c,d]
    simp only [volume,balance,twist,transpose_smul,Matrix.smul_apply,smul_eq_mul] at v o z w ⊢
    exact ⟨by linear_combination t^2*v,by linear_combination t^2*o,
      by linear_combination t*z,by linear_combination t*w⟩
  exact ⟨fun U Y e t _ => (all U Y e t).1,fun U Y e t _ => (all U Y e t).2.1,
    fun U Y e t _ => (all U Y e t).2.2.1,fun U Y e t _ => (all U Y e t).2.2.2⟩

omit [CommRing R] in
theorem ext_one {X Y : Mat 1 R} (a : X l l=Y l l) (b : X l r=Y l r)
    (c : X r l=Y r l) (d : X r r=Y r r) : X=Y := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j
  · exact a
  · exact b
  · exact c
  · exact d

theorem no_infinity : Clear (datum K) := by
  intro Y hz
  obtain ⟨v,b,c,d⟩ := four_valid
  have g := hz _ v
  have e := hz _ b
  have s := hz _ c
  have t := hz _ d
  obtain ⟨v₀,b₀,c₀,d₀⟩ := read (datum K) 0 Y
  rw [v₀] at g
  rw [b₀] at e
  rw [c₀] at s
  rw [d₀] at t
  simp [twist,datum,l,r] at s t
  change Y l r=0 at s
  change Y r l=0 at t
  simp [volume,balance,s,t] at g e
  apply ext_one _ s t _
  all_goals
    rcases g with u|u <;> simp [u] at e ⊢
    grind

end SP03.PrimeFiber.One
