module
public import SP03.SymCompressSection

/-! The moving part of the chart satisfies both quadratic systems modulo
the linear span and its products with one invariant variable. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Marked
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Place SymRank
open _root_.SP03.SymmetricCut.Compressed.Pencil

set_option maxHeartbeats 4000000

namespace Tail
abbrev E := Residue.Alg sample
abbrev M := Mat 4 E
abbrev f := algebraMap k E
abbrev L := F (Residue.read chart) 1
abbrev B := Submodule.span k (Set.range (fixedVars chart))
abbrev T := step (fixedVars chart) L

def inside (V : Submodule k E) (X : M) := ∀ i j, X i j ∈ V

theorem letter_in (r : Reduced 4) : letter (Residue.read chart) r ∈ L :=
  ⟨X r,Window.var_mem _,rfl⟩

theorem lower : B ≤ L :=
  Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact letter_in _)

theorem product {a b : E} (u : a ∈ B) (v : b ∈ L) : a * b ∈ T := by
  have e : B ≤ T.comap (LinearMap.mulRight k b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact step_times v i
  exact e u

namespace inside
variable {V : Submodule k E} {X Y : M}

theorem add (a : inside V X) (b : inside V Y) : inside V (X+Y) :=
  fun i j => V.add_mem (a i j) (b i j)

theorem sub (a : inside V X) (b : inside V Y) : inside V (X-Y) :=
  fun i j => V.sub_mem (a i j) (b i j)

theorem tr (a : inside V X) : inside V Xᵀ := fun i j => a j i

theorem left (a : inside V X) (D : Mat 4 k) : inside V (f.mapMatrix D * X) := by
  intro i j
  rw [Matrix.mul_apply]
  refine V.sum_mem fun b _ => ?_
  exact (Algebra.smul_def (D i b) (X b j)) ▸ V.smul_mem _ (a b j)

theorem right (a : inside V X) (D : Mat 4 k) : inside V (X * f.mapMatrix D) := by
  intro i j
  rw [Matrix.mul_apply]
  refine V.sum_mem fun b _ => ?_
  rw [mul_comm]
  exact (Algebra.smul_def (D b j) (X i b)) ▸ V.smul_mem _ (a i b)

theorem prod (a : inside B X) (b : inside L Y) : inside T (X*Y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun l _ => product (a i l) (b l j)

theorem prod' (a : inside L X) (b : inside B Y) : inside T (X*Y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun l _ => by rw [mul_comm]; exact product (b l j) (a i l)

end inside

abbrev J : M := -Matrix.J (Fin 4) E
abbrev Jk : Mat 4 k := -Matrix.J (Fin 4) k

theorem jmap : f.mapMatrix Jk = J := by
  rw [Jk,J,map_neg,RingHom.mapMatrix_apply,Matrix.map_J]

theorem jlow : inside L J := by
  rw [← jmap]
  intro i j
  exact ⟨C (Jk i j),Window.const_mem _ _,(Residue.read chart).commutes _⟩

theorem source {X : M} (D : Mat 4 k)
    (eq : eqs (f.mapMatrix D) X = 0) (x : inside L X) : inside T (quadratic X) := by
  let H := (f.mapMatrix D)ᵀ * X * J
  have h : inside L H := by
    have a := (x.left Dᵀ).right Jk
    rw [jmap] at a
    exact a
  have a : quadratic X = J - (H + Hᵀ) := by
    change Xᵀ*J*X-J+(((f.mapMatrix D-X)ᵀ*X*J)+((f.mapMatrix D-X)ᵀ*X*J)ᵀ) = 0 at eq
    rw [← sub_eq_zero,← eq]
    simp only [quadratic,H,J,transpose_sub,Matrix.sub_mul]
    abel
  rw [a]
  exact fun i j => Submodule.mem_sup_left ((jlow.sub (h.add h.tr)) i j)

theorem reduce {X Y : M} (D : Mat 4 k) (eq : eqs (f.mapMatrix D) X = 0)
    (y : inside L Y) (u : inside B (X-Y)) : inside T (quadratic Y) := by
  have x : inside L X := by
    have a : inside L (X-Y) := fun i j => lower (u i j)
    simpa only [sub_add_cancel] using a.add y
  have d : inside T (Xᵀ*X*J - Yᵀ*Y*J) := by
    have h := ((u.tr.prod x).add (y.tr.prod' u)).right Jk
    rw [jmap,transpose_sub,Matrix.sub_mul,Matrix.mul_sub] at h
    convert h using 1
    rw [Matrix.add_mul,Matrix.sub_mul,Matrix.sub_mul]
    abel
  have b : inside T (Xᵀ*J*X - Yᵀ*J*Y) := by
    have h := ((u.tr.right Jk).prod x).add ((y.tr.right Jk).prod' u)
    rw [jmap,transpose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub] at h
    convert h using 1
    abel
  have h := ((source D eq x).sub b).add (d.add d.tr)
  convert h using 1
  simp only [quadratic,J,transpose_sub]
  abel

end Tail

theorem tail (Y : Mat 4 (Residue.Alg sample))
    (e : ∀ s, Y (pixel s).1 (pixel s).2 = reconstruct s) :
    ∀ i j, PrimeLift.quadratic Y i j ∈ step (fixedVars chart) (F (Residue.read chart) 1) ∧
      PrimeLift.quadratic Yᵀ i j ∈ step (fixedVars chart) (F (Residue.read chart) 1) := by
  let X := Residue.matrix (data sample)
  have v : Function.Surjective pixel := by
    have b : ∀ i : Entry 4, ∃ s, pixel s=i := by decide +kernel
    exact b
  have y : Tail.inside Tail.L Y := by
    intro i j
    obtain ⟨s,h⟩ := v (i,j)
    rw [← show (pixel s).1 = i from congrArg Prod.fst h,
        ← show (pixel s).2 = j from congrArg Prod.snd h,e]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Tail.letter_in _)
  have u : Tail.inside Tail.B (X-Y) := by
    intro i j
    obtain ⟨s,h⟩ := v (i,j)
    rw [← show (pixel s).1 = i from congrArg Prod.fst h,
        ← show (pixel s).2 = j from congrArg Prod.snd h,Matrix.sub_apply,e]
    exact reconstruct_diff s
  have r := Residue.point (data sample)
  have a := Tail.reduce (data sample) r y u
  have two' : IsUnit (2:Tail.E) := by simpa only [map_ofNat] using two.map Tail.f
  have t := transpose_equations two' r
  have b := Tail.reduce (data sample)ᵀ t y.tr (by rw [← transpose_sub]; exact u.tr)
  exact fun i j => ⟨a i j,b i j⟩

#print axioms tail

end SP03.SymmetricCut.Compressed.Marked
end
