module
public import SP03.JointBridgePower
public import SP03.PolarPlace

/-! Transfer of the symmetric projective obstruction to independent
complex diagonal data. No preservation of reducedness is assumed. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JointBridge
open Matrix Gauge.Plane.Pole Gauge.Plane.Pole.Cut PrimeFiber PrimeLift
open Gauge.Plane.Pole.Cut.Verify.Symmetric
set_option maxHeartbeats 1500000
variable {d : Idx 4 → ℂ} {W : ComplexMat 4} {U X : Mat 4 F}

abbrev diagonalSet := Gauge.Plane.Pole.Cut.Verify.Symmetric.positions

theorem diagonal_sample (a : AlgebraicIndependent ℚ d) :
    Gauge.Plane.Pole.Sample diagonalSet (diagonal d) := by
  constructor
  · intro i j h; exact diagonal_apply_ne _ h
  let e (x : diagonalSet) := x.val.1
  have k (x : diagonalSet) : x.val.1=x.val.2 := x.property
  have j : Function.Injective e := fun i r w =>
    Subtype.ext (Prod.ext w ((k i).symm.trans (w.trans (k r))))
  have eq : (fun x : diagonalSet => flat (diagonal d) x.val)=d ∘ e := by
    funext i
    change diagonal d i.val.1 i.val.2=d i.val.1
    rw [← k i,diagonal_apply_eq]
  rw [eq]
  exact a.comp _ j

theorem no_symmetric_direction (a : AlgebraicIndependent ℚ d)
    (z : Cone diagonalSet (diagonal d) W) (t : Wᵀ=W) : W=0 := by
  let p := 1009
  let : Fact p.Prime := ⟨by norm_num [p]⟩
  let : CharP (k p) p := characteristic p
  have v (i j) (n : (i,j)∉diagonalSet) : witness i j=0 := diagonal_apply_ne _ n
  obtain ⟨g,U,u,y⟩ := Polar.Chart.place p (diagonal_sample a) witness v
  by_contra n
  have ne : g.toRingHom.mapMatrix W≠0 :=
    fun r => n (Matrix.map_injective g.injective (r.trans (map_zero g.toRingHom.mapMatrix).symm))
  obtain ⟨i,j,B,b,w,e⟩ := PrimeFiber.normalize ne
  have r := z.map g.toRingHom
  rw [u,e] at r
  have c := Cut.reflect (inc p) Subtype.val_injective (descaling b r)
  have h := c.map (red p)
  rw [y] at h
  have s : Bᵀ=B := by
    have l : (g.toRingHom.mapMatrix W)ᵀ=g.toRingHom.mapMatrix W :=
      congrArg (fun Y => g.toRingHom.mapMatrix Y) t
    rw [e,transpose_smul] at l
    apply Matrix.map_injective (show Function.Injective (inc p) from Subtype.val_injective)
    ext x z
    exact mul_left_cancel₀ b (congrArg (fun M => M x z) l)
  have sb : ((red p).mapMatrix B)ᵀ=(red p).mapMatrix B :=
    congrArg (fun Y => (red p).mapMatrix Y) s
  have q : red p (B i j)=0 := congrArg (fun M => M i j) (no_direction h sb)
  rw [w,map_one] at q
  exact one_ne_zero q

/-- Any pole at this datum must break transpose symmetry in its leading coefficient. -/
theorem asymmetric_leading (a : AlgebraicIndependent ℚ d) (c : critical U X)
    (b : over (diagonal d) U) {q : ℚ} (k : q<0) (l : low q X)
    (s : (part q X)ᵀ=part q X) : part q X=0 := by
  obtain ⟨f⟩ := complex_model
  have y := (Series.transport f _ _).mp c
  have u := transpose_branch c
  have r := orth_critical c b.1 l
  have w := orth_critical u b.1.tr l.tr
  rw [b.2] at r
  rw [part_transpose,part_transpose,b.2] at w
  have i : central 0 (part q X) := by
    refine ⟨infinity_critical c b.1 l k,?_⟩
    rw [transpose_zero,← part_transpose]
    exact infinity_critical u b.1.tr l.tr k
  have off (i j) (v : (i,j)∈diagonalSet) : part q X i j=0 := by
    obtain ⟨δ,z⟩ := (diagonal_sample a).diff v
    have o := critical_perpendicular y l k.ne b.1 δ
    rwa [b.2,z,pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at o
  exact no_symmetric_direction a (from_direction i r w off) s

theorem symmetric_bounded (a : AlgebraicIndependent ℚ d) (c : critical U X)
    (b : over (diagonal d) U) (t : Xᵀ=X) : low 0 X := by
  by_contra e
  have z : X≠0 := by rintro rfl; exact e (fun _ _ _ _ => rfl)
  obtain ⟨q,l,n⟩ := leading z
  have k : q<0 := lt_of_not_ge fun u => e (l.mono u)
  exact n (asymmetric_leading a c b k l (by rw [← part_transpose,t]))

end SP03.Series.JointBridge
