module
public import SP03.PrimeCompleteness
public import SP03.MatchingPlace

/-! A right inverse certificate in full dimension. All sums are evaluated
at the six indices in a fixed order. -/
@[expose] public section
noncomputable section
namespace SP03.Triple
open Matrix PrimeLift PrimeFiber Matching

instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev M := Mat 3 F
abbrev I := Idx 3

def all (p : I → Bool) :=
  p (.inl 0) && p (.inl 1) && p (.inl 2) && p (.inr 0) && p (.inr 1) && p (.inr 2)
theorem each {p : I → Bool} (u : all p=true) (i : I) : p i=true := by
  simp only [all,Bool.and_eq_true] at u
  rcases i with i|i <;> fin_cases i <;> tauto

def same (X Y : M) := all fun i => all fun j => decide (X i j = Y i j)
theorem identical {X Y : M} (s : same X Y=true) : X=Y :=
  Matrix.ext fun i j => of_decide_eq_true (each (each s i) j)

def dot6 (A B : M) : M := of fun i j =>
  A i (.inl 0)*B (.inl 0) j + A i (.inl 1)*B (.inl 1) j + A i (.inl 2)*B (.inl 2) j +
  (A i (.inr 0)*B (.inr 0) j + A i (.inr 1)*B (.inr 1) j + A i (.inr 2)*B (.inr 2) j)

theorem dot_ok (A B : M) : dot6 A B = A*B := by
  ext i j
  simp [dot6,Matrix.mul_apply,Fin.sum_univ_three,add_assoc]

def rootTest (U X : M) : Bool :=
  let J := -Matrix.J (Fin 3) F
  let B := dot6 (dot6 (U-X)ᵀ X) J
  same (dot6 (dot6 Xᵀ J) X-J+(B+Bᵀ)) 0

def applySlope (U X H : M) : M :=
  let J := -Matrix.J (Fin 3) F
  let B := dot6 (dot6 (U-X)ᵀ H) J - dot6 (dot6 Hᵀ X) J
  dot6 (dot6 Hᵀ J) X + dot6 (dot6 Xᵀ J) H + (B+Bᵀ)
def invTest (U X : M) (B : I → I → M) :=
  all fun i => all fun j => same (applySlope U X (B i j)) (single i j 1)

theorem checked {U X : M} {B : I → I → M} (a : rootTest U X = true)
    (b : invTest U X B = true) : Simple U X := by
  refine ⟨?_,?_⟩
  · apply identical
    simpa only [rootTest,eqs,dot_ok] using a
  rw [jac_det,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot]
  apply Finite.injective_iff_surjective.mpr
  intro Y
  let v := Matrix.stdBasis F I I
  have t (a : I × I) : op U X (B a.1 a.2)=v a := by
    rw [Matrix.stdBasis_eq_single]
    have h := identical (each (each b a.1) a.2)
    simp only [applySlope,dot_ok] at h
    exact h
  exact ⟨∑ a, (v.repr Y a) • B a.1 a.2,by
    rw [map_sum]; simp only [map_smul,t]; exact v.sum_repr Y⟩

def values : I → F := Sum.elim ![8,6,0] ![13,10,3]
def target : M := diagonal values

def idx (i : I) := Sum.elim (fun a : Fin 3 => a.val) (fun a : Fin 3 => 3+a.val) i
def table (v : Array Nat) : M := of fun i j => (v[6*idx i+idx j]?.getD 0 : ℕ)
def rightInv (v : Nat) (a b : I) : M :=
  of fun i j => ((v >>> (5*((6*idx a+idx b)*36+6*idx i+idx j))) % 32 : ℕ)

end SP03.Triple
