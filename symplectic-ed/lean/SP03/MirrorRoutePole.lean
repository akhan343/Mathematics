module
public import SP03.MirrorRoutePower
public import SP03.JointBridgePole
public import SP03.TripleMirror

/-! Transfer of the mirror projective obstruction to independent
complex diagonal data. No preservation of reducedness is assumed. -/
@[expose] public section
noncomputable section
namespace SP03.Series.MirrorRoute
open JointBridge
open Matrix Gauge.Plane.Pole Gauge.Plane.Pole.Cut PrimeFiber PrimeLift
open Gauge.Plane.Pole.Cut.Verify.Mirror
set_option maxHeartbeats 1500000
variable {d : Idx 4 → ℂ} {W : ComplexMat 4} {U X : Mat 4 F}

theorem no_mirror_direction (a : AlgebraicIndependent ℚ d)
    (z : Cone diagonalSet (diagonal d) W) (t : Sector W) : W=0 := by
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
  have sb : Sector ((red p).mapMatrix B) := by
    intro x z n
    have l : g.toRingHom.mapMatrix W x z = 0 := by
      change g (W x z) = 0
      rw [t x z n,map_zero]
    rw [e] at l
    change g (W i j) * (inc p) (B x z) = 0 at l
    have o : B x z = 0 := Subtype.val_injective ((mul_eq_zero.mp l).resolve_left b)
    change red p (B x z) = 0
    rw [o,map_zero]
  have q : red p (B i j)=0 := congrArg (fun M => M i j) (no_direction h sb)
  rw [w,map_one] at q
  exact one_ne_zero q

/-- Any pole at this datum must break mirror symmetry in its leading coefficient. -/
theorem off_block_leading (a : AlgebraicIndependent ℚ d) (c : critical U X)
    (b : over (diagonal d) U) {q : ℚ} (k : q<0) (l : low q X)
    (s : Sector (part q X)) : part q X=0 := by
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
  exact no_mirror_direction a (from_direction i r w off) s

theorem block_bounded (a : AlgebraicIndependent ℚ d) (c : critical U X)
    (b : over (diagonal d) U) (t : Sector X) : low 0 X := by
  by_contra e
  have z : X≠0 := by rintro rfl; exact e (fun _ _ _ _ => rfl)
  obtain ⟨q,l,n⟩ := leading z
  have k : q<0 := lt_of_not_ge fun u => e (l.mono u)
  apply n (off_block_leading a c b k l ?_)
  intro i j hij
  change (X i j).coeff q = 0
  rw [t i j hij]
  rfl

theorem sector_of_mirror {K : Type} [Field K] [CharZero K] {Y : Mat 4 K}
    (t : Triple.mirror Y=Y) : Sector Y := by
  intro i j hij
  have h := congrArg (fun Z => Z i j) t
  have g : -(Y i j) = Y i j := by
    cases i <;> cases j <;> simp_all [Triple.mirror,Triple.parity]
  have k : (2:K)*Y i j=0 := by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact g
  exact (mul_eq_zero.mp k).resolve_left (by norm_num)

theorem mirror_bounded (a : AlgebraicIndependent ℚ d) (c : critical U X)
    (b : over (diagonal d) U) (t : Triple.mirror X=X) : low 0 X :=
  block_bounded a c b (sector_of_mirror t)

end SP03.Series.MirrorRoute
