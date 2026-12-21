module
public import SP03.PlaneMirror

/-! The leading direction of any pole over a diagonal datum has rank at least two. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


def constants : ℂ →+* integral :=
  (HahnSeries.C : ℂ →+* F).codRestrict integral C_mem

theorem rank_reduction (T : Mat m integral) :
    (T.map reduction).rank ≤ (T.map integral.subtype).rank := by
  let r := (T.map reduction).rank
  obtain ⟨A,B,D,E,h,u,v⟩ := thin_factor (r:=r) (T.map reduction) rfl
  let G := Dᵀ.map constants
  let H := E.map constants
  have a : G.map reduction=Dᵀ := by
    ext i j; change (HahnSeries.single (0:ℚ) (Dᵀ i j)).coeff 0=_
    simp
  have b : H.map reduction=E := by
    ext i j; change (HahnSeries.single (0:ℚ) (E i j)).coeff 0=_
    simp
  have t : reduction (G*T*H).det=1 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    simp only [Matrix.map_mul, a,b,h,← Matrix.mul_assoc,u,Matrix.one_mul,back_pair v,det_one]
  have w : ((G*T*H).map integral.subtype).det≠0 := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    intro z
    have j : (G*T*H).det=0 := integral.subtype_injective (by rw [z,map_zero])
    simp [j] at t
  have k := rank_of_det_ne_zero w
  rw [Fintype.card_fin] at k
  change r ≤ _
  rw [← k]
  simp only [Matrix.map_mul]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_initial (l : low q Z) : (Series.part q Z).rank ≤ Z.rank := by
  let t : F := HahnSeries.single (-q) 1
  have w : low 0 (t • Z) := by
    intro i j r h
    change (HahnSeries.single (-q) (1:ℂ) * Z i j).coeff r=0
    rw [HahnSeries.coeff_single_mul,l i j _ (by linarith),mul_zero]
  obtain ⟨T,a,b⟩ := integral_represent w
  have p : Series.part 0 (t • Z)=Series.part q Z := by
    ext i j
    change (HahnSeries.single (-q) (1:ℂ) * Z i j).coeff 0=(Z i j).coeff q
    rw [HahnSeries.coeff_single_mul,zero_sub,neg_neg,one_mul]
  have n : t≠0 := HahnSeries.single_ne_zero one_ne_zero
  have g := rank_reduction T
  rwa [a,b,p,rank_smul_of_mem_nonZeroDivisors Z (mem_nonZeroDivisors_of_ne_zero n)] at g

variable {d : Idx m → ℂ}

structure Direction (d : Idx m → ℂ) (Y : ComplexMat m) : Prop where
  nz : Y ≠ 0
  origin : central 0 Y
  right : Orth (diagonal d) Y
  left : Orth (diagonal d) Yᵀ
  diag : ∀ i,Y i i=0
  mate : ∀ i,Y i i.swap=0
  lower : 2 ≤ Y.rank

theorem obstruction (a : AlgebraicIndependent ℚ d)
    (h : central (f.mapMatrix U) (f.mapMatrix Z)) (b : over (diagonal d) U)
    (e : ¬low 0 Z) :
    ∃ q : ℚ, q < 0 ∧ low q Z ∧ Direction d (Series.part q Z) ∧
      (Series.part q Z).rank ≤ (f.mapMatrix Z).rank := by
  have v : Z≠0 := by rintro rfl; exact e (fun _ _ _ _ => rfl)
  obtain ⟨q,l,n⟩ := leading v
  have k : q<0 := lt_of_not_ge fun u => e (l.mono u)
  have s : side (f.mapMatrix Uᵀ) (f.mapMatrix Zᵀ) := h.2
  have t := lead_orth h.1 b.1 l
  have r := lead_orth s b.1.tr l.tr
  rw [b.2] at t
  rw [part_transpose,part_transpose,b.2,diagonal_transpose] at r
  have y := zero_diagonal a h l k.ne b
  have c : central 0 (Series.part q Z) := by
    refine ⟨leading_side h.1 b.1 l k,?_⟩
    rw [transpose_zero,← part_transpose]
    exact leading_side s b.1.tr l.tr k
  refine ⟨q,k,l,⟨n,c,t,r,y,zero_mate a t r,two_rows a t r y n⟩,?_⟩
  change _ ≤ (Z.map f.toRingHom).rank
  rw [Matrix.rank_map]
  exact rank_initial l

end Pole

end SP03.Series.Gauge.Plane
end

