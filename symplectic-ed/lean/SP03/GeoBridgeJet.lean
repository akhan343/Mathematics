module
public import SP03.GeoBridgeExcess

/-! First-order evaluation of the tensor and its tangent generators over the dual numbers. All products use ordinary transpose. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

open TrivSqZeroExt

variable {ι κ ν : Type}

def pair (x y : ℂ) : Jet := (x,y)
def jet (A P : Matrix ι κ ℂ) : Matrix ι κ Jet := Matrix.of fun i j => pair (A i j) (P i j)

theorem jet_add (A P B Q : Matrix ι κ ℂ) :
    jet A P + jet B Q=jet (A+B) (P+Q) := rfl

theorem jet_tr (A P : Matrix ι κ ℂ) : (jet A P)ᵀ=jet Aᵀ Pᵀ := rfl

theorem jet_mul [Fintype κ] (A P : Matrix ι κ ℂ) (B Q : Matrix κ ν ℂ) :
    jet A P * jet B Q = jet (A*B) (P*B+A*Q) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_sum]
    rfl
  rw [TrivSqZeroExt.snd_sum]
  change (∑ k, (A i k*Q k j + P i k*B k j))=(P*B+A*Q) i j
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,Finset.sum_add_distrib,add_comm]

theorem jet_trace [Fintype ι] (A P : Matrix ι ι ℂ) :
    (jet A P).trace = pair A.trace P.trace := by
  rw [trace]
  exact TrivSqZeroExt.ext (TrivSqZeroExt.fst_sum _ _) (TrivSqZeroExt.snd_sum _ _)

theorem jet_zero : jet (0 : Matrix ι κ ℂ) 0=0 := rfl

def jetPairing (X Y : Mat m Jet) := (Xᵀ * Y).trace

theorem jet_pairing (X P Y Q : ComplexMat m) :
    jetPairing (jet X P) (jet Y Q) = pair (pairing X Y) (pairing P Y + pairing X Q) := by
  rw [jetPairing,jet_tr,jet_mul,jet_trace,trace_add]; rfl

def leftJet (A : Tall m r ℂ) (x : Dir m r) := jet A (x.1.val*A)
def rightJet (B : Tall m r ℂ) (x : Dir m r) := jet B (x.2.1.val*B)
def coreJet (K : Sq r ℂ) (x : Dir m r) := jet K x.2.2

theorem jet_isotropic (h : Aᵀ*std m ℂ*A=0) {P : Tall m r ℂ} :
    (jet A P)ᵀ * jet (std m ℂ) 0 * jet A P=0 ↔ variation A P := by
  rw [jet_tr,jet_mul,jet_mul,Matrix.mul_zero,add_zero,h,variation]
  constructor
  · intro t
    exact Matrix.ext fun i j => congrArg (fun X : Sq r Jet => TrivSqZeroExt.snd (X i j)) t
  intro t
  rw [t,jet_zero]

theorem jet_tensor (A B : Tall m r ℂ) (K : Sq r ℂ) (x : Dir m r) :
    matrix (leftJet A x) (rightJet B x) (coreJet K x)=
      jet (matrix A B K) (speed A B K x) := by
  rw [matrix,leftJet,rightJet,coreJet,jet_tr,jet_mul,jet_mul,speed_expand,Matrix.add_mul]
  unfold matrix
  rw [add_right_comm]

def jetSpeed (A B : Tall m r Jet) (K : Sq r Jet) (y : Dir m r) :=
  jet y.1.val 0 * matrix A B K + matrix A B K * (jet y.2.1.val 0)ᵀ +
    matrix A B (jet y.2.2 0)

theorem jet_speed (A B : Tall m r ℂ) (K : Sq r ℂ) (x y : Dir m r) :
    jetSpeed (leftJet A x) (rightJet B x) (coreJet K x) y =
      jet (speed A B K y) (second A B K x y) := by
  rw [jetSpeed,jet_tensor,jet_tr,jet_mul,jet_mul,jet_add,show matrix (leftJet A x) (rightJet B x) (jet y.2.2 0) =
      leftJet A x * jet y.2.2 0 * (rightJet B x)ᵀ from rfl,
    leftJet,rightJet,jet_tr,jet_mul,jet_mul,jet_add]
  simp only [speed,second,action,matrix,Matrix.zero_mul,Matrix.mul_zero,transpose_zero,
    zero_add,add_zero,transpose_mul,Matrix.mul_assoc]

def jetLog (U X H : Mat m Jet) :=
  jetPairing U X * jetPairing X H - jetPairing X X * jetPairing U H

theorem jet_log (U : ComplexMat m) (A B : Tall m r ℂ) (K : Sq r ℂ) (x y : Dir m r) :
    jetLog (jet U 0) (matrix (leftJet A x) (rightJet B x) (coreJet K x))
      (jetSpeed (leftJet A x) (rightJet B x) (coreJet K x) y) =
      pair (logNumerator U (matrix A B K) (speed A B K y)) (logDeriv U A B K x y) := by
  rw [jet_tensor,jet_speed,jetLog,jet_pairing,jet_pairing,jet_pairing,jet_pairing]
  have k (V : ComplexMat m) : pairing 0 V=0 := by rw [pairing_swap,p_zero]
  rw [k,k,zero_add,zero_add]
  apply TrivSqZeroExt.ext
  · rfl
  rw [TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_mul,TrivSqZeroExt.snd_mul]
  simp only [pair,logDeriv,TrivSqZeroExt.snd,TrivSqZeroExt.fst,smul_eq_mul,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
  ring

end SP03.Series.Flags.Bridge
end
