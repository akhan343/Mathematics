module
public import SP03.SymBoundaryFrame

/-! All ordered coefficients are entries of the Macaulay generators or
of their linear multiples, with the unused final trace excluded. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def evalQ (f : Letter → Letter → F) : R :=
  ∑ a, ∑ b, f a b • ((X a : R) * X b)

theorem quad_eval (u : Array ℕ) (i j : Ix) :
    evalQ (fun a b => (bilinear (row u a.val) (row u b.val) (num i) (num j) : F)) =
    quadratic (assemble u) i j := by
  have e (a b : Letter) :
      (bilinear (row u a.val) (row u b.val) (num i) (num j) : F) =
        SymHidden.B (decode u a) (decode u b) i j := by
    rw [bilinear,cast_total,B_entry]
    simp only [Nat.cast_add,Nat.cast_mul,cast_sign,num_dual,decode,of_apply]
  have both (Y : Letter → Mat 4 R) :
      SymHidden.B (∑ a, Y a) (∑ b, Y b) = ∑ a, ∑ b, SymHidden.B (Y a) (Y b) := by
    rw [Finset.sum_comm (f:=fun a b => SymHidden.B (Y a) (Y b))]
    simp only [SymHidden.B,transpose_sum,Matrix.sum_mul,Matrix.mul_sum,Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  change _ = SymHidden.B (assemble u) (assemble u) i j
  rw [assemble,both,Matrix.sum_apply,evalQ]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [B_smul,← B_map,Matrix.smul_apply,smul_eq_mul,mul_comm ((X a : R) * X b),e,Algebra.smul_def]
  rfl

theorem trace_eval (u : Array ℕ) (k : Letter) :
    evalQ (fun a b => ((if k.val = a.val then total 8 fun i => get (row u b.val) i i
      else 0 : ℕ) : F)) = X k * (assemble u).trace := by
  rw [evalQ,Finset.sum_eq_single k]
  · rw [assemble,Matrix.trace_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [ite_eq_left rfl,cast_total,Matrix.trace_smul,smul_eq_mul,← map_trace,← mul_assoc,
      Algebra.smul_def,mul_comm]
    rfl
  · intro a _ h
    have ne : k.val ≠ a.val := fun t => h (Fin.ext t.symm)
    simp [ne]
  · simp

theorem pair_eval (u v : Array ℕ) :
    evalQ (fun a b => (total 8 (fun i => total 8 fun j =>
      get (row u a.val) i j * get (row v b.val) j i) : F)) =
    (assemble u * assemble v).trace := by
  rw [evalQ,assemble,assemble,Matrix.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,← map_mul,← map_trace,
    smul_eq_mul,mul_comm ((X a : R) * X b),Algebra.smul_def]
  simp only [cast_total,Nat.cast_mul,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    decode,Matrix.of_apply]

def forbidden (p : Bool) : ℕ := if p then 160 else 161

variable {v t b c : Array ℕ} (ok : between 0 32 (frameTest v t b c))
include ok

theorem row_mem (p : Bool) (r : Fin 162) (allow : r.val ≠ forbidden p) :
    evalQ (fun i j => (term v t b c r.val i.val j.val : F)) ∈ valid Marked.chart p 2 := by
  by_cases h : r.val < 128
  · let s : Fin 64 := ⟨r.val%64,by omega⟩
    obtain ⟨l,m⟩ := num_pixel s
    have z : num (Marked.pixel s).2 = r.val%8 := m.trans (by dsimp [s]; omega)
    by_cases g : r.val < 64
    · have e := raw Marked.chart p (.inl (false,Marked.pixel s))
      rw [geom ok,leading] at e
      simp only [term,h,g,ite_true,← z,show r.val%64/8 = num (Marked.pixel s).1 from l.symm,
        quad_eval]
      exact e
    · have e := raw Marked.chart p (.inl (true,Marked.pixel s))
      rw [geom ok,leading,ite_eq_left rfl,trans_Y ok] at e
      simp only [term,h,g,ite_true,ite_false,← z,
        show r.val%64/8 = num (Marked.pixel s).1 from l.symm,quad_eval]
      exact e
  by_cases g : r.val < 160
  · let k : Letter := ⟨r.val-128,by change _ < 32; omega⟩
    have e := Steps.times (raw Marked.chart p (.inr none)) k
    rw [geom ok,leading,mul_Y ok] at e
    simp only [term,h,g,ite_false,ite_true,show r.val-128 = k.val from rfl,trace_eval]
    exact e
  have e := raw Marked.chart p (.inr (some false))
  rw [geom ok,leading] at e
  cases p with
  | false =>
    have a : r.val = 160 := by simp only [forbidden,ite_false,Bool.false_eq_true] at allow; omega
    simp only [term,a,show ¬160<128 by decide,lt_self_iff_false,ite_false,ite_true,pair_eval]
    simpa only [degree,Bool.false_eq_true,ite_false,pow_one,mul_Y ok] using e
  | true =>
    have a : r.val ≠ 160 := allow
    simp only [term,h,g,a,ite_false,pair_eval]
    change ((Jm R * assemble v * Jm R * constDᵀ) * (assemble v * constDᵀ)^1).trace ∈
      valid Marked.chart true 2 at e
    rwa [pow_one,mul_Y ok,twist_Y ok] at e

#print axioms row_mem
end SP03.SymBoundary
end
