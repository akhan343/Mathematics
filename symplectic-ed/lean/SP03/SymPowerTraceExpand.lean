module
public import SP03.SymPowerTraceCoeff

/-! Translate the coefficient matrices back to the actual homogeneous
quartics on the marked chart. The mixed case uses the sum of the two
orders of the product. Cyclicity of trace supplies twice the generator. -/
@[expose] public section
noncomputable section
namespace SP03.SymPower.Trace
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden SymBoundary
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def expand (M : Column → V) : Mat 4 R :=
  ∑ i, mon Tables.cols i • (algebraMap F R).mapMatrix (M i)

theorem expand_add (M N : Column → V) :
    expand (fun i => M i + N i) = expand M + expand N := by
  simp only [expand,map_add,smul_add,Finset.sum_add_distrib]

theorem assemble_product (u v : Array ℕ) :
    expand (upperM u v) = assemble u * assemble v := by
  apply Matrix.ext
  intro i j
  let f (a b : Letter) := (decode u a * decode v b) i j
  have he : evalQ f = (assemble u * assemble v) i j := by
    rw [evalQ,assemble,assemble,Matrix.sum_mul,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.mul_sum,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← map_mul,Matrix.smul_apply,
      smul_eq_mul,mul_comm ((X a : R) * X b),Algebra.smul_def]
    rfl
  rw [← he,as_cols Tables.shape_ok,expand,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have v0 : upperM u v k i j = polarize f (pair Tables.cols k).1 (pair Tables.cols k).2 := by
    simp only [upperM,polarize,f]
    split <;> simp
  rw [Matrix.smul_apply,smul_eq_mul,Algebra.smul_def,mul_comm (mon _ k),← v0]
  rfl

theorem expand_trace (p : Bool)
    (ok : ∀ a k : Column, (read (row (table p) a.val) k.val : F) =
      (coeffM p a * coeffM false k).trace) :
    ∑ a : Column, ∑ k : Column, (read (row (table p) a.val) k.val : F) •
      (mon Tables.cols a * mon Tables.cols k) =
        (expand (coeffM p) * expand (coeffM false)).trace := by
  rw [expand,expand,Matrix.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [ok,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,← map_mul,← map_trace,
    smul_eq_mul,mul_comm (mon _ a * mon _ k),Algebra.smul_def]

theorem doubled (B C : Mat 4 R) :
    ((C*B+B*C)*(B*B)).trace = (C*B^3).trace + (C*B^3).trace := by
  rw [add_mul,Matrix.trace_add,Matrix.mul_assoc C,Matrix.mul_assoc B C,
    Matrix.trace_mul_comm B,Matrix.mul_assoc C (B*B)]
  rw [show B^3 = B*(B*B) by rw [pow_succ',pow_two],Matrix.mul_assoc B B B]

theorem expanded_mem (p : Bool) :
    (expand (coeffM p) * expand (coeffM false)).trace ∈ valid Marked.chart p 4 := by
  have e := raw Marked.chart p (.inr (some true))
  rw [geom Tables.frames,leading] at e
  cases p with
  | false =>
    change ((assemble Tables.basis * constDᵀ) * (assemble Tables.basis * constDᵀ)^3).trace ∈
      valid Marked.chart false 4 at e
    rw [mul_Y Tables.frames] at e
    change (expand (upperM Tables.B Tables.B) * expand (upperM Tables.B Tables.B)).trace ∈ _
    rw [assemble_product,Matrix.mul_assoc,← pow_two,← pow_succ']
    exact e
  | true =>
    change ((Jm R * assemble Tables.basis * Jm R * constDᵀ) *
      (assemble Tables.basis * constDᵀ)^3).trace ∈ valid Marked.chart true 4 at e
    rw [mul_Y Tables.frames,twist_Y Tables.frames] at e
    change (expand (fun i => upperM Tables.C Tables.B i + upperM Tables.B Tables.C i) *
      expand (upperM Tables.B Tables.B)).trace ∈ _
    rw [expand_add,assemble_product,assemble_product,assemble_product,doubled]
    exact Submodule.add_mem _ e e

#print axioms expanded_mem
end SP03.SymPower.Trace
end
