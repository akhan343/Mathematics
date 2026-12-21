module
public import SP03.FlagRelation
public import SP03.GaugeJet

/-! The full tensor incidence over arbitrary rings. The core may have any rank, including degenerations inside a fixed bundle. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Gauge
variable {r : ℕ} {R : Type} [CommRing R] {J V : Mat m R} {A B : Tall m r R}
  {K S T : Sq r R}

def matrix (A B : Tall m r R) (K : Sq r R) := A*K*Bᵀ

structure Station (J V : Mat m R) (A B : Tall m r R) (K S T : Sq r R) : Prop where
  isoA : Aᵀ*J*A=0
  isoB : Bᵀ*J*B=0
  core : Aᵀ*(V-matrix A B K)*B=0
  skewS : Sᵀ = -S
  skewT : Tᵀ = -T
  first : (V-matrix A B K)*B*Kᵀ = J*A*S
  second : (V-matrix A B K)ᵀ*A*K = J*B*T

theorem Station.envelope (x : Station J V A B K S T)
    {a : R} (h : a*2=1) (j : Jᵀ = -J) {d : R →+ R} (u : Leib d) (q : diff d J=0) :
    ((V-matrix A B K)ᵀ * diff d (matrix A B K)).trace=0 := by
  let W := V-matrix A B K
  have b : ((W*B*Kᵀ)ᵀ*diff d A).trace=0 :=
    x.first.symm ▸ orth_variation h j u q x.isoA x.skewS
  have c : ((Wᵀ*A*K)ᵀ*diff d B).trace=0 :=
    x.second.symm ▸ orth_variation h j u q x.isoB x.skewT
  have o : Bᵀ*Wᵀ*A=0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero,← Matrix.mul_assoc]
      using congrArg Matrix.transpose x.core
  change (Wᵀ*diff d (A*K*Bᵀ)).trace=0
  rw [dmul u,dmul u,dtr,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add]
  have l : (Wᵀ*(diff d A*K*Bᵀ)).trace=0 := by
    rw [transpose_mul,transpose_mul,transpose_transpose] at b
    rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm,
      ← Matrix.mul_assoc]
    exact b
  have t : (Wᵀ*(A*diff d K*Bᵀ)).trace=0 := by
    rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,o,Matrix.zero_mul,
      trace_zero]
  have y : (Wᵀ*(A*K*(diff d B)ᵀ)).trace=0 := by
    rw [← Matrix.mul_assoc,trace_mul_comm,← trace_transpose,transpose_mul,transpose_transpose,
      ← Matrix.mul_assoc,c]
  rw [l,t,y,zero_add,zero_add]

/-- Every first-order deformation of a stationary tensor fixing the data
has zero first-order image in the ambient matrix space. -/
theorem tensor_rigid (a : AlgebraicIndependent ℚ (flat U)) {A B : Tall m r Jet}
    {K S T : Sq r Jet}
    (x : Station ((std m ℂ).map liftC) (U.map liftC) A B K S T) :
    diff eps (matrix A B K)=0 := by
  apply Matrix.ext
  intro i j
  obtain ⟨d,f⟩ := independent_free a (flat (single i j 1))
  have k : md d U = single i j 1 := Matrix.ext fun i j => f (i,j)
  have t := reciprocity (prolong_rule d) eps_rule (commute d) (lifted U)
    (x.envelope half skew_J (prolong_rule d)
      (by rw [prolonged,md_std,Matrix.map_zero liftC (map_zero liftC)]))
    (x.envelope half skew_J eps_rule (lifted _))
  rw [prolonged,k,map_single,map_one,transpose_single,trace_single_mul,one_smul] at t
  exact t

end SP03.Series.Flags
end
