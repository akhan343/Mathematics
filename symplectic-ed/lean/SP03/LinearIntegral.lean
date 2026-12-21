module
public import SP03.ClearDenominators

/-! A valuation criterion for any branch of the transverse linear
problem. No splitting of the fraction field is needed. -/
@[expose] public section
noncomputable section
namespace SP03.Pencil
open Matrix
variable {m : ℕ} {L : Type} [Field L] [CharZero L]
  {R S : Type} [CommRing R] [CommRing S]

def J (m : ℕ) (R : Type) [CommRing R] : Mat m R := fromBlocks 0 1 (-1) 0

omit [CharZero L] in
theorem changeJ (f : R →+* L) : f.mapMatrix (J m R) = std m L := by
  rw [std_blocks]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [J,Matrix.one_apply,apply_ite f]

def Z (j U Y : Mat m R) := j * (Uᵀ * Y * j)
def M (j U : Mat m R) := -(j * (Uᵀ * j * U))

theorem square {U X : Mat m L} (h : linearCrit U X) :
    let a := Z (std m L) U X
    aᵀ * std m L = std m L * a ∧ a * a = M (std m L) U := by
  obtain ⟨s,K,⟨k,e⟩,_⟩ := linear_normal.mp h
  have r : Uᵀ * X * std m L = -K := by
    simpa only [residual,add_sub_cancel_left] using
      (multiplier_extract s (congrArg (X+·) e) k)
  have g : Uᵀ * std m L * U = -(K * std m L * K) := by
    rw [e,transpose_mul,transpose_mul,std_transpose,show Kᵀ = _ from k]
    simp only [mul_neg,neg_mul,Matrix.mul_assoc,std_square,one_mul,neg_neg]
    rw [← Matrix.mul_assoc (std m L) X,← Matrix.mul_assoc Xᵀ,← Matrix.mul_assoc Xᵀ,
      show Xᵀ * std m L * X = _ from s]
  simp only [Z,M,r,g,transpose_mul,transpose_neg,show Kᵀ = _ from k,std_transpose,
    mul_neg,neg_mul,neg_neg,Matrix.mul_assoc,← Matrix.mul_assoc (std m L) (std m L),
    std_square,one_mul,mul_one,and_self]

def relations (j U Y : Mat m R) (t : R) :=
  let a := Z j U Y
  let b := M j U
  aᵀ * j = j * a ∧ a * b = b * a ∧ a * a = t^2 • b

theorem relations_scaled {U X : Mat m L} (h : linearCrit U X) (t : L) :
    relations (std m L) U (t • X) t := by
  obtain ⟨s,q⟩ := square h
  let a := Z (std m L) U X
  have c : a * M (std m L) U = M (std m L) U * a := by
    rw [← q]; exact (Matrix.mul_assoc _ _ _).symm
  have e : Z (std m L) U (t • X) = t • a := by simp [Z,a]
  simp only [relations,e,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,pow_two]
  exact ⟨congrArg (t • ·) s,congrArg (t • ·) c,congrArg ((t*t) • ·) q⟩

theorem map_Z (f : R →+* S) (j U Y : Mat m R) :
    f.mapMatrix (Z j U Y) = Z (f.mapMatrix j) (f.mapMatrix U) (f.mapMatrix Y) := by
  simp only [Z,map_mul]
  rfl
theorem map_M (f : R →+* S) (j U : Mat m R) :
    f.mapMatrix (M j U) = M (f.mapMatrix j) (f.mapMatrix U) := by
  simp only [M,map_neg,map_mul]; rfl
theorem map_s (f : R →+* S) (t : R) (X : Mat m R) :
    f.mapMatrix (t • X) = (f t) • f.mapMatrix X := by ext i j; simp

theorem map_relations (f : R →+* S) (j U Y : Mat m R) (t : R) :
    relations (f.mapMatrix j) (f.mapMatrix U) (f.mapMatrix Y) (f t) ↔
    let a := Z j U Y
    let b := M j U
    f.mapMatrix (aᵀ * j) = f.mapMatrix (j * a) ∧
    f.mapMatrix (a*b) = f.mapMatrix (b*a) ∧ f.mapMatrix (a*a) = f.mapMatrix (t^2 • b) := by
  have tr (X : Mat m R) : f.mapMatrix Xᵀ = (f.mapMatrix X)ᵀ := rfl
  simp only [relations,map_mul,tr,map_Z,map_M,map_s,map_pow]

omit [CharZero L] in
theorem transfer_relations (f : R →+* L) (inj : Function.Injective f) (g : R →+* ℂ)
    {j U Y : Mat m R} {t : R}
    (h : relations (f.mapMatrix j) (f.mapMatrix U) (f.mapMatrix Y) (f t)) :
    relations (g.mapMatrix j) (g.mapMatrix U) (g.mapMatrix Y) (g t) := by
  have a : Function.Injective (fun X : Mat m R => f.mapMatrix X) := by
    intro B C e
    exact Matrix.ext fun i k => inj (congrArg (fun X => X i k) e)
  obtain ⟨s,c,q⟩ := (map_relations _ _ _ _ _).mp h
  exact (map_relations _ _ _ _ _).mpr
    ⟨congrArg g.mapMatrix (a s),congrArg g.mapMatrix (a c),congrArg g.mapMatrix (a q)⟩

theorem linear_integral (A : Subring L) (ord : Ordered A) (ρ : A →+* ℂ) (unit : UnitTest A ρ)
    (U : Mat m A) (split : Split (U.map ρ))
    {X : Mat m L} (c : linearCrit (U.map A.subtype) X) :
    ∀ i j, X i j ∈ A := by
  intro i j
  by_contra bad
  obtain ⟨t,Y,rt,eq,nz⟩ := clear_pole A ord unit bad
  have h : relations (A.subtype.mapMatrix (J m A)) (A.subtype.mapMatrix U)
      (A.subtype.mapMatrix Y) (A.subtype t) := by
    rw [changeJ,show A.subtype.mapMatrix Y = _ from eq]
    exact relations_scaled c _
  have r := transfer_relations A.subtype Subtype.val_injective ρ h
  rw [changeJ,rt] at r
  obtain ⟨s,k,q⟩ := r
  rw [zero_pow (by decide : 2 ≠ 0),zero_smul] at q
  exact nz (no_leading split (nil_zero split s k q))
theorem map_linear (f : R →+* L) (j U Y : Mat m R) (e : f.mapMatrix j = std m L) :
    linearCrit (f.mapMatrix U) (f.mapMatrix Y) ↔
    f.mapMatrix (Yᵀ * j * Y) = f.mapMatrix j ∧
    f.mapMatrix (Uᵀ * Y * j)ᵀ = f.mapMatrix (-(Uᵀ * Y * j)) := by
  have tr (X : Mat m R) : f.mapMatrix Xᵀ = (f.mapMatrix X)ᵀ := rfl
  have g : linearCrit (f.mapMatrix U) (f.mapMatrix Y) ↔
      critical (f.mapMatrix Y + f.mapMatrix U) (f.mapMatrix Y) := by
    simp [critical,linearCrit]
  rw [g,polynomial_system]
  simp only [residual,add_sub_cancel_left,Sp,skew,map_mul,tr,map_neg,e]

theorem linear_specialize (A : Subring L) (ord : Ordered A) (ρ : A →+* ℂ) (unit : UnitTest A ρ)
    (U : Mat m A) (split : Split (U.map ρ))
    {X : Mat m L} (c : linearCrit (U.map A.subtype) X) :
    ∃ Y : Mat m A, Y.map A.subtype = X ∧ linearCrit (U.map ρ) (Y.map ρ) := by
  let Y : Mat m A := of fun i j => ⟨X i j,linear_integral A ord ρ unit U split c i j⟩
  have inj : Function.Injective (fun Z : Mat m A => A.subtype.mapMatrix Z) := by
    intro B C e
    exact Matrix.ext fun i k => Subtype.ext (congrArg (fun X => X i k) e)
  obtain ⟨s,t⟩ := (map_linear A.subtype (J m A) U Y (changeJ _)).mp c
  exact ⟨Y,rfl,(map_linear ρ (J m A) U Y (changeJ _)).mpr
    ⟨congrArg ρ.mapMatrix (inj s),congrArg ρ.mapMatrix (inj t)⟩⟩

end SP03.Pencil

namespace SP03
open Matrix

/-- The entire linear specialization conclusion for valuation subrings
with complex residues. No construction of the ambient Puiseux branch is
presupposed in the count or the regularity assertion. -/
theorem transverse_specialization (m : ℕ) : OnOpen fun u : Coords m =>
    Nonempty ({X // linearCrit (matrixOf u) X} ≃ Fin (2^m)) ∧
    (∀ X, linearCrit (matrixOf u) X → Function.Bijective (linearJac (matrixOf u) X)) ∧
    ∀ (L : Type) [Field L] [CharZero L] (A : Subring L), Pencil.Ordered A →
      ∀ ρ : A →+* ℂ, Pencil.UnitTest A ρ →
      ∀ U : Mat m A, U.map ρ = matrixOf u →
      ∀ X : Mat m L, linearCrit (U.map A.subtype) X →
        ∃ Y : Mat m A, Y.map A.subtype = X ∧ linearCrit (matrixOf u) (Y.map ρ) := by
  refine ((generic_transverse m).and (Pencil.generic_split m)).mono ?_
  rintro u ⟨⟨count,reg⟩,split⟩
  refine ⟨count,reg,?_⟩
  intro L _ _ A ord ρ unit U e X c
  rw [← e] at split ⊢
  exact Pencil.linear_specialize A ord ρ unit U split c

end SP03
end
