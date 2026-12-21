module
public import SP03.SteinDegree

/-! Infinitesimal covariance of the normalized rational map. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

def dual (M : Sq m) := -Mᵀ
def Moves (δ : Derivation ℚ ℂ ℂ) (A M N : Sq m) := A.map δ=M*A-A*N
variable {M N L A B : Sq m} {δ : Derivation ℚ ℂ ℂ}

theorem dual_dual (M : Sq m) : dual (dual M)=M := by
  rw [dual,dual,transpose_neg,transpose_transpose,neg_neg]

namespace Moves
theorem one (δ : Derivation ℚ ℂ ℂ) (M : Sq m) : Moves δ 1 M M := by
  rw [Moves,Matrix.one_mul,Matrix.mul_one,sub_self]
  ext; simp [Matrix.one_apply,apply_ite δ,δ.map_one_eq_zero]

theorem add (a : Moves δ A M N) (b : Moves δ B M N) : Moves δ (A+B) M N := by
  rw [Moves,Matrix.map_add δ (map_add δ),show A.map δ=_ from a,show B.map δ=_ from b,
    Matrix.mul_add,Matrix.add_mul]
  abel
theorem sub (a : Moves δ A M N) (b : Moves δ B M N) : Moves δ (A-B) M N := by
  rw [Moves,Matrix.map_sub δ (map_sub δ),show A.map δ=_ from a,show B.map δ=_ from b,
    Matrix.mul_sub,Matrix.sub_mul]
  abel
theorem mul (a : Moves δ A M N) (b : Moves δ B N L) : Moves δ (A*B) M L := by
  rw [Moves,deriv_product,show A.map δ=_ from a,show B.map δ=_ from b]
  noncomm_ring
theorem trans (a : Moves δ A M N) : Moves δ Aᵀ (dual N) (dual M) := by
  rw [Moves,Matrix.transpose_map,show A.map δ=_ from a,transpose_sub,transpose_mul,
    transpose_mul,dual,dual,neg_mul,mul_neg]
  abel
theorem inv (a : Moves δ A M N) (u : IsUnit A.det) : Moves δ A⁻¹ N M := by
  have t := one δ M
  rw [Moves,Matrix.one_mul,Matrix.mul_one,sub_self,← mul_nonsing_inv A u,
    deriv_product,show A.map δ=_ from a] at t
  have e := congrArg (A⁻¹ * ·) t
  rw [Matrix.mul_add,← Matrix.mul_assoc A⁻¹ A,nonsing_inv_mul _ u,Matrix.one_mul,
    Matrix.mul_zero,Matrix.sub_mul,Matrix.mul_assoc M,mul_nonsing_inv _ u,
    Matrix.mul_one,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    nonsing_inv_mul _ u,Matrix.one_mul] at e
  rw [Moves]
  linear_combination (norm:=abel) e

theorem scale (a : Moves δ A M N) (z : ℂ) (e : δ z=0) : Moves δ (z • A) M N := by
  have t : (z • A).map δ=z • A.map δ := by
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Derivation.leibniz,e,mul_zero,add_zero]
  rw [Moves,t,show A.map δ=_ from a,smul_sub,Matrix.mul_smul,Matrix.smul_mul]

theorem force (a : Moves δ A M M) (b : Moves δ B M (dual M)) :
    Moves δ (rhs A B) M (dual M) := by
  have t := b.trans
  rw [dual_dual] at t
  have w := a.add (one δ M)
  exact (w.mul b).add (t.mul w.trans)

theorem solution (a : Moves δ A M M) (b : Moves δ B M (dual M)) (u : Regular A) :
    Moves δ (solve A B) M (dual M) := by
  let Z := solve A B
  have t : A*Z*Aᵀ-Z=B := (solve_iff u).mpr rfl
  have h := congrArg (fun C => C.map δ) t
  rw [Matrix.map_sub δ (map_sub δ),deriv_product,deriv_product,show A.map δ=_ from a,
    show Aᵀ.map δ=_ from a.trans,show B.map δ=_ from b,← t] at h
  change Z.map δ=M*Z-Z*dual M
  apply regular_iff.mp u
  rw [action,action]
  linear_combination (norm:=noncomm_ring) h

theorem propagate {b c C : Sq m} (a : Moves δ C M M) (s : Moves δ b M (dual M))
    (t : Moves δ c (dual M) M) (o : Omega C) :
    Moves δ (psi b c C) (dual M) (dual M) := by
  have q := s.trans
  rw [dual_dual] at q
  have r : Moves δ c (dual M) (dual (dual M)) := by rwa [dual_dual]
  have l : Moves δ (first b C) M (dual M) := a.solution (a.force q) o.2
  have g := a.trans.solution (a.trans.force r) (regular_trans o.2)
  rw [dual_dual] at g
  have h : Moves δ (second c C) (dual M) M := g
  have k := ((a.add (one δ _)).inv (plus_unit o.2)).trans
  rw [psi_formula o,sq]
  exact ((((h.mul a).mul l).sub (t.mul l)).sub (h.mul s)).add
    ((k.mul k).scale 16 (by simpa using δ.map_algebraMap 16))
end Moves

end SP03.Stein
