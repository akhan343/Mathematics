module
public import SP03.RationalPaths

/-! Irreducibility of the generic distance eliminant over the rational
function field in the entries of the datum. -/
@[expose] public section
noncomputable section
namespace SP03
variable {m : ℕ}

theorem misses_value {u : Coords m} (a : AlgebraicIndependent ℚ u)
    (φ : DataField m →+* ℂ) {p : Polynomial (DataField m)} (ne : p ≠ 0)
    (lt : p.natDegree < edDegree m) :
    ∃ X, critical (matrixOf u) X ∧ (p.map φ).eval (value (matrixOf u) X) ≠ 0 := by
  classical
  by_contra! bad
  obtain ⟨b⟩ := independent_count a
  let A := fun i => (b.symm i).val
  let v := fun i => value (matrixOf u) (A i)
  have c (i) : critical (matrixOf u) (A i) := (b.symm i).property
  have f := independent_free a
  have inj : Function.Injective v := fun i j e =>
    b.symm.injective (Subtype.ext (value_injective (U:=matrixOf u) f (c i) (c j) e))
  have sub : Finset.univ.image v ⊆ (p.map φ).roots.toFinset := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Polynomial.map_ne_zero ne)).mpr
      (bad _ (c i)))
  have le := ((Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)).trans
    (Polynomial.card_roots' _)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,
    Polynomial.natDegree_map] at le
  exact lt.not_ge le

/-- If a product is a relation on the generic fiber, the factors cannot
each be nonzero somewhere over algebraically independent data. -/
theorem product_obstruction {U V X Y : ComplexMat m}
    (a : AlgebraicIndependent ℚ (flat U))
    (φ ψ : DataField m →+* ℂ)
    (g : ∀ i, φ (dataVar m i) = flat U i) (k : ∀ i, ψ (dataVar m i) = flat V i)
    (cx : critical U X) (cy : critical V Y) {p q : Polynomial (DataField m)}
    (eq : ValueIdentity m (p*q))
    (hp : (p.map φ).eval (value U X) ≠ 0) (hq : (q.map ψ).eval (value V Y) ≠ 0) :
    False := by
  obtain ⟨W,Z,w,z,w₀,w₁,z₀,z₁,crit⟩ := incidence_path cx cy
  let u := fun t => flat (W t)
  have h : ∀ i, PolyFn fun t => u t i := fun i => w i.1 i.2
  have inf := independent_infinite h (by simpa only [u,w₀] using a)
  obtain ⟨r,_,hr,_,rr⟩ := RationalOn.eval h (w.objective z) p
  obtain ⟨s,_,hs,_,ss⟩ := RationalOn.eval h (w.objective z) q
  have nr : r 0 ≠ 0 := by
    obtain ⟨n,e⟩ := rr 0 φ (by simpa only [u,w₀] using g)
    rw [← e]
    exact mul_ne_zero (by simpa only [w₀,z₀] using hp) n
  have ns : s 1 ≠ 0 := by
    obtain ⟨n,e⟩ := ss 1 ψ (by simpa only [u,w₁] using k)
    rw [← e]
    exact mul_ne_zero (by simpa only [w₁,z₁] using hq) n
  apply inf
  apply ((hr.finite_zero nr).union (hs.finite_zero ns)).subset
  intro t ht
  obtain ⟨χ,e⟩ := embed_data (u:=u t) ht
  have v := value_root (U:=W t) χ e (crit t) eq
  rw [Polynomial.IsRoot.def,Polynomial.map_mul,Polynomial.eval_mul] at v
  rcases mul_eq_zero.mp v with r0|s0
  · left
    exact (rr t χ e).2.symm.trans (by simp only [r0,zero_mul])
  · right
    exact (ss t χ e).2.symm.trans (by simp only [s0,zero_mul])

theorem eliminant_irreducible (m : ℕ) : Irreducible (distanceEliminant m) := by
  have size := eliminant_degree m
  have ne := eliminant_ne m
  refine irreducible_iff.mpr ⟨fun u => ?_, ?_⟩
  · have h := Polynomial.natDegree_eq_zero_of_isUnit u
    have le := (degree_bounds m).1
    omega
  intro p q e
  by_contra! nonunits
  have pn : p ≠ 0 := by intro h; simp [e,h] at ne
  have qn : q ≠ 0 := by intro h; simp [e,h] at ne
  have pd := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit pn nonunits.1)
  have qd := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit qn nonunits.2)
  rw [e,Polynomial.natDegree_mul pn qn] at size
  obtain ⟨u,a,_⟩ := independent_on_open (generic_good m)
  obtain ⟨φ,g⟩ := embed_data a
  obtain ⟨X,cx,hx⟩ := misses_value a φ pn (by omega)
  obtain ⟨Y,cy,hy⟩ := misses_value a φ qn (by omega)
  exact product_obstruction (U:=matrixOf u) (V:=matrixOf u) a φ φ g g cx cy
    (e ▸ eliminant_identity m) hx hy

end SP03
end
