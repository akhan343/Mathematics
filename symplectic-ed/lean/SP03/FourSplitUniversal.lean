module
public import SP03.FourSplitComparison
public import SP03.JointBridgeSigned

/-! Scheme-level substitution, so that no radicality of the diagonal ideal is needed. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open MvPolynomial
abbrev coord (d : I₄ → ℂ) (i j : I₄) : A d := Ideal.Quotient.mk (ideal (diagonal d)) (X (i,j))
abbrev alg (d : I₄ → ℂ) := algebraMap ℂ (A d)
def Z (d : I₄ → ℂ) : Mat 4 (A d) := Matrix.of (coord d)
def param (d : I₄ → ℂ) : Mat 4 (A d) := (alg d).mapMatrix (diagonal d)

theorem point (d : I₄ → ℂ) : eqs (param d) (Z d)=0 := by
  let q := Ideal.Quotient.mk (ideal (diagonal d))
  change eqs (q.mapMatrix (constMat (diagonal d))) (q.mapMatrix (generic 4 ℂ))=0
  rw [← eqs_map]
  ext i j
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i,j),rfl⟩)

def pull {f : ℂ →+* A d} {Y : Mat 4 (A d)} (h : eqs (f.mapMatrix (diagonal d)) Y=0) :
    A d →+* A d := by
  let t := eval₂Hom f (PrimeFiber.entries Y)
  apply Ideal.Quotient.lift (ideal (diagonal d)) t
  suffices s : ideal (diagonal d) ≤ RingHom.ker t from fun _ v => s v
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker]
  change t.mapMatrix (eqs (constMat (diagonal d)) (generic 4 ℂ)) i.1 i.2 = 0
  unfold t
  rw [eqs_map,sub_generic,sub_const,h]; rfl

theorem pull_coord {f : ℂ →+* A d} {Y : Mat 4 (A d)} (h : eqs (f.mapMatrix (diagonal d)) Y=0)
    (i j) : pull h (coord d i j) = Y i j :=
  eval₂Hom_X' f (PrimeFiber.entries Y) (i,j)
theorem pull_alg {f : ℂ →+* A d} {Y : Mat 4 (A d)} (h : eqs (f.mapMatrix (diagonal d)) Y=0)
    (z : ℂ) : pull h (alg d z)=f z := eval₂Hom_C f (PrimeFiber.entries Y) z

theorem on_coords {f g : A d →+* A d}
    (c : ∀ z, f (alg d z)=g (alg d z)) (t : ∀ i j, f (coord d i j)=g (coord d i j)) :
    f = g := by
  let q := Ideal.Quotient.mk (ideal (diagonal d))
  have k : f.comp q = g.comp q := by
    apply MvPolynomial.ringHom_ext
    · exact c
    exact fun u => t u.1 u.2
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun k p

end SP03.Triple.FourSplit
end
