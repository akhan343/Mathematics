module
public import SP03.BoundaryProducts

/-! Transport selected commutation minors from a residue ring. The coefficient map
to the field of the calculation must be injective. No inverse to reduction is used. -/
@[expose] public section
noncomputable section
namespace SP03.Window.Boundary
open Module Submodule Certificate Matrix
variable {ι ρ K J : Type} [Field K] [Fintype ι] [Fintype J] {p : ρ → P ι K} {d r : ℕ}
variable {A B : Type} [CommRing A] [CommRing B]

def selected (c : Fin r → Option ι → J → A)
    (z : Fin r → Option ι × J) :=
  Matrix.of (fun a t => c t (z a).1 (z a).2)

omit [Fintype ι] [Fintype J] in
theorem minor (f : A →+* K) (inj : Function.Injective f) (g : A →+* B)
    {c : Fin r → Option ι → J → A} {z : Fin r → Option ι × J}
    (nz : (g.mapMatrix (selected c z)).det ≠ 0)
    {w : Fin r → Option ι → J → K} (h : ∀ t i j, w t i j=f (c t i j)) :
    LinearIndependent K w := by
  have a : (f.mapMatrix (selected c z)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff f inj).mpr fun u => nz (by rw [← RingHom.map_det,u,map_zero])
  have b := Matrix.linearIndependent_cols_of_det_ne_zero a
  rw [Fintype.linearIndependent_iff] at b ⊢
  intro l y
  apply b
  ext i
  have k := congrArg (fun x : Option ι → J → K => x (z i).1 (z i).2) y
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,h,Matrix.col_apply,
    RingHom.mapMatrix_apply,Matrix.map_apply,selected,Matrix.of_apply] using k

variable [DecidableEq ι]

def row (i k : Option ι) (v : Option ι → J → A) (a : Option ι) (j : J) :=
  (if a=i then v k j else 0) - (if a=k then v i j else 0)

theorem transfer {x : J → Alg p}
    (h : ∀ y ∈ imageAt p d, ∃ v : J → K, ∑ j, v j • x j=y)
    (f : A →+* K) (inj : Function.Injective f) (g : A →+* B)
    {v : Fin r → Option ι → J → A} {i k : Fin r → Option ι}
    (table : ∀ t, ∃ y : Alg p, ∀ a, ∑ j, f (v t a j) • x j=gen p a * y)
    {z : Fin r → Option ι × J}
    (nz : (g.mapMatrix (selected (fun t => row (i t) (k t) (v t)) z)).det ≠ 0) :
    affineDim p (d+1) + r ≤ (Fintype.card ι+1)*Fintype.card J := by
  refine propagate h (v:=fun t a j => f (v t a j)) (i:=i) (k:=k) table (minor f inj g nz ?_)
  intro t a j
  simp only [relation,slot,row,Pi.sub_apply]
  split_ifs <;> simp

end SP03.Window.Boundary
end
