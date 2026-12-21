module
public import SP03.SmallCensus

/-! The only algebraic residues of critical values are the finitely many
levels allowed by an involution with symplectic eigenspaces. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix Ray Polynomial
open scoped Polynomial.Bivariate

variable {m : ℕ} {U Z M : ComplexMat m} {P : ℂ[X][Y]}

def level (m j : ℕ) : ℂ := 2*(m:ℂ)-4*(j:ℂ)

theorem half_trace {P : ComplexMat m} (s : Pᵀ=P) (p : P*P=P)
    (r : std m ℂ * P = P * std m ℂ) : ∃ k : ℕ, P.trace = 2*(k:ℂ) := by
  let A := std m ℂ * P
  have x : A*A= -P := by
    rw [show A=_ from rfl,Matrix.mul_assoc,← Matrix.mul_assoc P,← r,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,std_square,neg_mul,one_mul,neg_mul,p]
  have y : P*A=A := by rw [show A=_ from rfl,← Matrix.mul_assoc,← r,Matrix.mul_assoc,p]
  have z : A*P=A := by rw [show A=_ from rfl,Matrix.mul_assoc,p]
  have t : A.trace=0 := by
    have g : Aᵀ= -A := by
      rw [show A=_ from rfl,transpose_mul,std_transpose,s,mul_neg,← r]
    have w := trace_transpose A
    rw [g,trace_neg] at w
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp w.symm)
  let B := (2:ℂ)⁻¹ • (P+Complex.I • A)
  have f : B*B=B := by
    have k : (P+Complex.I • A)*(P+Complex.I • A) = (2:ℂ) • (P+Complex.I • A) := by
      rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,p,Matrix.mul_smul,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Complex.I_mul_I,
        neg_one_smul,x,y,z,neg_neg,two_smul]
      abel
    rw [show B=_ from rfl,Matrix.smul_mul,Matrix.mul_smul,k,inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)]
  refine ⟨B.rank,?_⟩
  rw [← trace_projection B f,show B=_ from rfl,trace_smul,trace_add,trace_smul,t,smul_zero,
    add_zero,smul_eq_mul,mul_inv_cancel_left₀ (by norm_num : (2:ℂ)≠0)]

theorem allowed (h : Stationary U Z) :
    ∃ j : ℕ, j ≤ m ∧ score Z = level m j := by
  let M := middle Z
  have r : Reflect M := reflected h
  have c : std m ℂ * M = M * std m ℂ := (rot_iff _).mp r.stable
  have tr : Mᵀ=M := by
    have b : rot (sharp M) = Mᵀ := by
      rw [rot_adj,rot,adj_neg,sharp_flip,neg_neg]
    rwa [r.adj,r.stable,eq_comm] at b
  have sc : score Z = M.trace := by
    rw [score,show (flipJ Z)ᵀ= -sharp Z by
      simp [flipJ,sharp,Matrix.mul_assoc],neg_mul]
    change _ = (sharp Z * -flipJ Z).trace
    rw [mul_neg]
  let A := (2:ℂ)⁻¹ • (1-M)
  have i : A*A=A := by
    have k : (1-M)*(1-M)=(2:ℂ) • (1-M) := by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,r.sq,two_smul]; abel
    rw [show A=_ from rfl,Matrix.smul_mul,Matrix.mul_smul,k,
      inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)]
  obtain ⟨j,g⟩ := half_trace (P:=A) (by rw [show A=_ from rfl,transpose_smul,transpose_sub,
      transpose_one,tr]) i (by rw [show A=_ from rfl,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,c])
  have l : j ≤ m := by
    have e : A.rank = 2*j := by
      rw [trace_projection A i] at g
      exact_mod_cast g
    have a := Matrix.rank_le_card_width A
    simp only [Idx,Fintype.card_sum,Fintype.card_fin,e] at a
    omega
  refine ⟨j,l,?_⟩
  rw [show A=_ from rfl,trace_smul,trace_sub,trace_one,smul_eq_mul] at g
  simp only [Idx,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] at g
  rw [sc,level]
  linear_combination -2*g

theorem level_algebraic (m j : ℕ) : IsAlgebraic ℚ (level m j) := by
  rw [constant_iff]
  intro d
  have q : d 2=0 := by rw [show (2:ℂ)=1+1 by norm_num,map_add]; simp
  have t : d 4=0 := by rw [show (4:ℂ)=2+2 by norm_num,map_add,q,zero_add]
  simp [level,Derivation.leibniz,t,q]

theorem algebraic_levels (a : AlgebraicIndependent ℚ (flat U)) (b : Realizes U P)
    {z : ℂ} (k : IsAlgebraic ℚ z) (v : rootMultiplicity z (P.map (evalRingHom 0)) ≠ 0) :
    ∃ j : ℕ, j ≤ m ∧ z=level m j := by
  rw [mult_level a b k] at v
  obtain ⟨x,t⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero v)).1
  rw [← t]
  exact allowed x.property

end SP03.Series.Small
end
