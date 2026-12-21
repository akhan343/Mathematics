module
public import SP03.TrianglePlace

/-! Lifting a left inverse without imposing additional equations in characteristic zero. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {α β γ : Type} {s : Place}
def Match (s : Place) (A : Matrix α β ℂ) (B : Matrix α β K) :=
  ∀ i j, At s (A i j) (B i j)

variable {A : Matrix α β ℂ} {a : Matrix α β K}
namespace Match

theorem lift (s : Place) (a : Matrix α β K) : Match s (of fun i j => ((a i j).val:ℂ)) a :=
  fun _ _ => At.coeff _ _

theorem mul [Fintype β] {B : Matrix β γ ℂ} {b : Matrix β γ K}
    (h : Match s A a) (g : Match s B b) : Match s (A*B) (a*b) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact At.sum fun k => (h _ _).mul (g _ _)

theorem apply [Fintype β] {v : β → ℂ} {u : β → K}
    (h : Match s A a) (g : ∀ i, At s (v i) (u i)) :
    ∀ i, At s ((A *ᵥ v) i) ((a *ᵥ u) i) :=
  fun i => At.sum fun k => (h i k).mul (g k)

variable [Fintype β] [DecidableEq β] {B : Matrix β β ℂ} {b : Matrix β β K}

theorem det (h : Match s B b) : At s B.det b.det := by
  unfold Match At at h
  choose M v u using h
  let L : Matrix β β (O p) := of M
  have x : s.j.mapMatrix L=B := Matrix.ext v
  have y : (red p).mapMatrix L=s.g.mapMatrix b := Matrix.ext u
  exact ⟨L.det, by rw [RingHom.map_det,x],by rw [RingHom.map_det,y,← RingHom.map_det]⟩

theorem adj (h : Match s B b) : Match s B.adjugate b.adjugate := by
  unfold Match At at h
  choose M v u using h
  let L : Matrix β β (O p) := of M
  have x : s.j.mapMatrix L=B := Matrix.ext v
  have y : (red p).mapMatrix L=s.g.mapMatrix b := Matrix.ext u
  intro i j
  refine ⟨L.adjugate i j,?_,?_⟩
  · change s.j.mapMatrix L.adjugate i j=_
    rw [RingHom.map_adjugate,x]
  · change (red p).mapMatrix L.adjugate i j=s.g.mapMatrix b.adjugate i j
    rw [RingHom.map_adjugate,RingHom.map_adjugate,y]

theorem left [Fintype α] (h : Match s A a) (L : Matrix β α K) (e : L*a=1) :
    ∃ W : Matrix β α ℂ, W*A=1 ∧ Match s W L := by
  let U : Matrix β α ℂ := of fun i j => ((L i j).val:ℂ)
  have u : Match s U L := lift s L
  have v : Match s (U*A) 1 := e ▸ u.mul h
  have z := v.det
  rw [det_one] at z
  have w : Match s (U*A)⁻¹ 1 := by
    intro i j
    have j1 := v.adj i j
    rw [adjugate_one] at j1
    rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul]
    simpa only [Ring.inverse_eq_inv,inv_one,one_mul] using
      (show At s ((U*A).det⁻¹ * (U*A).adjugate i j) (1⁻¹ * (1:Matrix β β K) i j)
        from (z.inv one_ne_zero).mul j1)
  refine ⟨(U*A)⁻¹ * U,?_,by simpa using w.mul u⟩
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (z.ne one_ne_zero))]

theorem inject [Fintype α] (h : Match s A a) (L : Matrix β α K) (e : L*a=1)
    {z : β → ℂ} (v : A *ᵥ z=0) : z=0 := by
  obtain ⟨W,t,_⟩ := h.left L e
  simpa only [← Matrix.mulVec_mulVec,t,one_mulVec] using
    (show (W*A) *ᵥ z=0 by rw [← Matrix.mulVec_mulVec,v,mulVec_zero])

end Match

end SP03.Triple.Triangle
