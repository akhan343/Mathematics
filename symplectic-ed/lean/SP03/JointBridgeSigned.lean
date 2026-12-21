module
public import SP03.JointBridgeFinite
public import SP03.MatchingTransfer

/-! Comparing transpose fixed loci after symplectic diagonal scaling. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JointBridge
open Matrix
variable {m : ℕ} {r s d e : Idx m → ℂ} {ε : ℂ}

/-- Simultaneously symplectic and orthogonal up to a common sign. -/
structure Phase (r : Idx m → ℂ) (ε : ℂ) : Prop where
  sign : ε=1 ∨ ε= -1
  square : ∀ i, r i*r i=ε
  sympl : ∀ i, r i*r i.swap=1

def rotate (r d : Idx m → ℂ) (i : Idx m) := r i*d i

theorem Phase.nonzero (a : Phase r ε) (i) : r i ≠ 0 := by
  intro z; have h := a.sympl i; rw [z, zero_mul] at h; exact zero_ne_one h

theorem Phase.reverse (a : Phase r ε) : Phase (r ∘ Sum.swap) ε := by
  refine ⟨a.sign,fun i => a.square i.swap,fun i => ?_⟩
  simpa using a.sympl i.swap

theorem Phase.inverse (a : Phase r ε) (X : ComplexMat m) :
    diagonal (r ∘ Sum.swap) * (diagonal r * X)=X := by
  ext i j
  rw [diagonal_mul,diagonal_mul,← mul_assoc,Function.comp_apply,mul_comm (r _),a.sympl,one_mul]

theorem Phase.indep (a : Phase r ε) (k : AlgebraicIndependent ℚ d) :
    AlgebraicIndependent ℚ (rotate r d) := by
  apply Matching.dense_data k
  intro δ w i
  have n := a.nonzero i
  have z : δ ε=0 := by rcases a.sign with e|e <;> simp [e]
  rw [← a.square i,Derivation.leibniz,smul_eq_mul,add_self_eq_zero] at z
  have g := (mul_eq_zero.mp z).resolve_left n
  specialize w i
  rw [rotate,Derivation.leibniz,g,smul_zero,add_zero,smul_eq_mul] at w
  exact (mul_eq_zero.mp w).resolve_left n

theorem Phase.transfer (a : Phase r ε) {U X : ComplexMat m} (h : critical U X) :
    critical (diagonal r*U) (diagonal r*X) := by
  let S := diagonal r
  have u : S * std m ℂ * S = std m ℂ := by
    ext i j
    have v := a.sympl i
    rcases i with i|i <;> rcases j with j|j <;>
      simp [S,std_blocks,Matrix.one_apply] <;> split <;> subst_vars <;> simp_all
  have v : S*S=ε • (1:ComplexMat m) := by
    unfold S; rw [diagonal_mul_diagonal]; ext i j
    simp [a.square,Matrix.diagonal_apply,Matrix.one_apply]
  change critical (S*U) (S*X)
  constructor
  · rw [Sp,transpose_mul,show Sᵀ=S from diagonal_transpose _,Matrix.mul_assoc Xᵀ,
      Matrix.mul_assoc Xᵀ,← Matrix.mul_assoc _ S X,u,← Matrix.mul_assoc]
    exact h.1
  · intro H z
    rw [pairing,← Matrix.mul_sub,transpose_mul,show Sᵀ=S from diagonal_transpose _,
      Matrix.mul_assoc S X,Matrix.mul_assoc,← Matrix.mul_assoc S S,v,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,trace_smul]
    exact (congrArg (ε • ·) (h.2 H z)).trans (smul_zero _)

theorem Phase.iff_critical (a : Phase r ε) {X : ComplexMat m} :
    critical (diagonal d) X ↔ critical (diagonal (rotate r d)) (diagonal r*X) := by
  rw [show diagonal (rotate r d)=diagonal r*diagonal d from (diagonal_mul_diagonal _ _).symm]
  refine ⟨a.transfer,fun h => ?_⟩
  simpa only [a.inverse] using a.reverse.transfer h

def transportSymmetric (f : ℂ ≃+* ℂ) (w : ∀ i, f (d i)=e i) :
    {X // critical (diagonal d) X ∧ Xᵀ=X} ≃ {X // critical (diagonal e) X ∧ Xᵀ=X} := by
  have p : f.mapMatrix (diagonal d)=diagonal e := by
    ext i j
    change f (diagonal _ i j)=_
    by_cases z : i=j
    · subst j; rw [diagonal_apply_eq,diagonal_apply_eq,w]
    · rw [diagonal_apply_ne _ z,diagonal_apply_ne _ z,map_zero]
  have h (X : ComplexMat m) : critical (diagonal d) X ∧ Xᵀ=X ↔
      critical (diagonal e) (f.mapMatrix X) ∧ (f.mapMatrix X)ᵀ=f.mapMatrix X := by
    rw [Series.transport f,p]
    refine and_congr_right fun _ => ?_
    exact ⟨fun u => congrArg (fun Y => f.mapMatrix Y) u,
      fun u => Matrix.map_injective f.injective u⟩
  let g : ComplexMat m ≃ ComplexMat m :=
    ⟨f.mapMatrix, f.symm.mapMatrix,fun _ => Matrix.ext fun _ _ => f.symm_apply_apply _,
      fun _ => Matrix.ext fun _ _ => f.apply_symm_apply _⟩
  exact g.subtypeEquiv h

variable {r s d : Idx 4 → ℂ}

abbrev TwistedFiber (d r : Idx 4 → ℂ) :=
  {X // critical (diagonal d) X ∧ (diagonal r * X)ᵀ = diagonal r * X}

def Phase.equiv (a : Phase r ε) (d : Idx 4 → ℂ) :
    TwistedFiber d r ≃ SymmetricFiber (rotate r d) := by
  let g : ComplexMat 4 ≃ ComplexMat 4 :=
    ⟨(diagonal r * ·), (diagonal (r ∘ Sum.swap) * ·), a.inverse, by
      intro X; simpa [Function.comp_def] using a.reverse.inverse X⟩
  exact g.subtypeEquiv (fun _ => and_congr a.iff_critical Iff.rfl)

theorem Phase.equal_card (a : Phase r ε) (k : AlgebraicIndependent ℚ d) :
    Nat.card (TwistedFiber d r) = Nat.card (SymmetricFiber d) := by
  obtain ⟨f,w⟩ := Series.conjugate (a.indep k) k
  exact Nat.card_congr ((a.equiv d).trans (transportSymmetric f w))

theorem Phase.finite (a : Phase r ε) (k : AlgebraicIndependent ℚ d) :
    Finite (TwistedFiber d r) := by
  let := symmetric_finite (a.indep k)
  exact Finite.of_equiv _ (a.equiv d).symm

end SP03.Series.JointBridge
