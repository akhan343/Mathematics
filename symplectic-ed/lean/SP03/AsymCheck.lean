module
public import SP03.TripleCheck

/-! Check four asymmetric witnesses over a common splitting prime. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Asym
open Matrix PrimeLift PrimeFiber Matching

abbrev prime := 14564399
set_option maxHeartbeats 2000000 in
instance : Fact (Nat.Prime prime) := ⟨by norm_num [prime]⟩
abbrev FieldP := ZMod prime
abbrev Point := Mat 3 FieldP

def same (X Y : Point) := all fun i => all fun j => decide (X i j = Y i j)
theorem identical {X Y : Point} (s : same X Y=true) : X=Y :=
  Matrix.ext fun i j => of_decide_eq_true (each (each s i) j)

def dot6 (A B : Point) : Point := of fun i j =>
  A i (.inl 0)*B (.inl 0) j + A i (.inl 1)*B (.inl 1) j + A i (.inl 2)*B (.inl 2) j +
  (A i (.inr 0)*B (.inr 0) j + A i (.inr 1)*B (.inr 1) j + A i (.inr 2)*B (.inr 2) j)

theorem dot_ok (A B : Point) : dot6 A B = A*B := by
  ext i j
  simp [dot6,Matrix.mul_apply,Fin.sum_univ_three,add_assoc]

def rootTest (U X : Point) : Bool :=
  let J := -Matrix.J (Fin 3) FieldP
  let B := dot6 (dot6 (U-X)ᵀ X) J
  same (dot6 (dot6 Xᵀ J) X-J+(B+Bᵀ)) 0

def applySlope (U X H : Point) : Point :=
  let J := -Matrix.J (Fin 3) FieldP
  let B := dot6 (dot6 (U-X)ᵀ H) J - dot6 (dot6 Hᵀ X) J
  dot6 (dot6 Hᵀ J) X + dot6 (dot6 Xᵀ J) H + (B+Bᵀ)
def invTest (U X : Point) (B : I → I → Point) :=
  all fun i => all fun j => same (applySlope U X (B i j)) (single i j 1)

theorem checked {U X : Point} {B : I → I → Point} (a : rootTest U X = true)
    (b : invTest U X B = true) : Simple U X := by
  refine ⟨?_,?_⟩
  · apply identical
    simpa only [rootTest,eqs,dot_ok] using a
  rw [jac_det,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot]
  apply Finite.injective_iff_surjective.mpr
  intro Y
  let v := Matrix.stdBasis FieldP I I
  have t (a : I × I) : op U X (B a.1 a.2)=v a := by
    rw [Matrix.stdBasis_eq_single]
    have h := identical (each (each b a.1) a.2)
    simp only [applySlope,dot_ok] at h
    exact h
  exact ⟨∑ a, (v.repr Y a) • B a.1 a.2,by
    rw [map_sum]; simp only [map_smul,t]; exact v.sum_repr Y⟩


def data : I → FieldP := Sum.elim ![4854800,2427398,2427402] ![2427401,9709598,7282200]
def datum : Point := diagonal data
def unpack (v : Array Nat) : Point := of fun i j => (v[6*idx i+idx j]?.getD 0 : ℕ)
def unpackInv (v : Nat) (a b : I) : Point :=
  of fun i j => ((v >>> (24*((6*idx a+idx b)*36+6*idx i+idx j))) % 16777216 : ℕ)

end SP03.Triple.Asym
