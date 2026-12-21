module
public import SP03.PacketBound

/-! A right inverse certificate in full dimension. All sums are evaluated
at the eight indices in a fixed order. -/
@[expose] public section
noncomputable section
namespace SP03.Quartet
open Matrix PrimeLift PrimeFiber Matching

abbrev F := ZMod 17
abbrev M := Mat 4 F
abbrev I := Idx 4

def all (p : I → Bool) :=
  p (.inl 0) && p (.inl 1) && p (.inl 2) &&
  p (.inl 3) && p (.inr 0) && p (.inr 1) && p (.inr 2) && p (.inr 3)
theorem each {p : I → Bool} (u : all p=true) (i : I) : p i=true := by
  simp only [all,Bool.and_eq_true] at u
  rcases i with i|i <;> fin_cases i <;> tauto

def same (X Y : M) := all fun i => all fun j => decide (X i j = Y i j)
theorem identical {X Y : M} (s : same X Y=true) : X=Y :=
  Matrix.ext fun i j => of_decide_eq_true (each (each s i) j)

def dot8 (A B : M) : M := of fun i j =>
  A i (.inl 0)*B (.inl 0) j + A i (.inl 1)*B (.inl 1) j + A i (.inl 2)*B (.inl 2) j +
  A i (.inl 3)*B (.inl 3) j +
  (A i (.inr 0)*B (.inr 0) j + A i (.inr 1)*B (.inr 1) j + A i (.inr 2)*B (.inr 2) j +
  A i (.inr 3)*B (.inr 3) j)

theorem dot_ok (A B : M) : dot8 A B = A*B := by
  ext i j
  simp [dot8,Matrix.mul_apply,Fin.sum_univ_four,add_assoc]

def rootTest (U X : M) : Bool :=
  let J := -Matrix.J (Fin 4) F
  let B := dot8 (dot8 (U-X)ᵀ X) J
  same (dot8 (dot8 Xᵀ J) X-J+(B+Bᵀ)) 0

def applySlope (U X H : M) : M :=
  let J := -Matrix.J (Fin 4) F
  let B := dot8 (dot8 (U-X)ᵀ H) J - dot8 (dot8 Hᵀ X) J
  dot8 (dot8 Hᵀ J) X + dot8 (dot8 Xᵀ J) H + (B+Bᵀ)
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

def idx (i : I) := Sum.elim (fun a : Fin 4 => a.val) (fun a : Fin 4 => 4+a.val) i
def rightInv (v : Nat) (a b : I) : M :=
  of fun i j => ((v >>> (5*((8*idx a+idx b)*64+8*idx i+idx j))) % 32 : ℕ)

end SP03.Quartet
