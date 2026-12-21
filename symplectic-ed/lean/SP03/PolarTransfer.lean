module
public import SP03.PolarPlace

/-! A chart test at infinity that permits a nonempty projective zero set. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar.Chart
open Matrix Gauge.Plane.Pole
variable {m : ℕ} {W P H : ComplexMat m}

open Cut PrimeFiber PrimeLift
set_option maxHeartbeats 850000
variable {p : ℕ} [Fact p.Prime] {S : Set (Entry m)} {D : ComplexMat m} {T : Mat m ℤ}

def Check (p : ℕ) [Fact p.Prime] (S : Set (Entry m)) (T : Mat m ℤ) :=
  ∀ B, Cone S (liftZ T (k p)) B → B≠0 →
    Clean B ∧ Clean Bᵀ ∧ B*(liftZ T (k p))ᵀ*B≠0

theorem transfer (a : Check p S T) (t : ∀ i j, (i,j)∉S → T i j=0)
    (h : Gauge.Plane.Pole.Sample S D) (z : Cone S D W) (n : W≠0) :
    Clean W ∧ Clean Wᵀ ∧ W*Dᵀ*W≠0 := by
  obtain ⟨g,U,u,y⟩ := place p h T t
  have ne : g.toRingHom.mapMatrix W ≠ 0 :=
    fun r => n (Matrix.map_injective g.injective (r.trans (map_zero g.toRingHom.mapMatrix).symm))
  obtain ⟨i,j,B,b,w,e⟩ := PrimeFiber.normalize ne
  have v := z.map g.toRingHom
  rw [u,e] at v
  have c := Cut.reflect (inc p) Subtype.val_injective (descaling b v)
  have r := c.map (red p)
  rw [y] at r
  have s : (red p).mapMatrix B ≠ 0 := by
    intro H
    have d : red p (B i j)=0 := congrArg (fun M => M i j) H
    rw [w,map_one] at d
    exact one_ne_zero d
  obtain ⟨l,d,jj⟩ := a _ r s
  have f : g.toRingHom.mapMatrix Wᵀ = g.toRingHom.mapMatrix W i j • (inc p).mapMatrix Bᵀ := by
    rw [show g.toRingHom.mapMatrix Wᵀ=(g.toRingHom.mapMatrix W)ᵀ from rfl]
    exact (congrArg Matrix.transpose e).trans (transpose_smul _ _)
  refine ⟨separate g b e l,separate g b f d,?_⟩
  intro x
  have q := congrArg g.toRingHom.mapMatrix x
  rw [map_mul,map_mul,show g.toRingHom.mapMatrix Dᵀ=(g.toRingHom.mapMatrix D)ᵀ from rfl,
    u,e,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,map_zero] at q
  have k : B*Uᵀ*B=0 := by
    apply Matrix.map_injective (show Function.Injective (inc p) from Subtype.val_injective)
    change (inc p).mapMatrix (B*Uᵀ*B)=(inc p).mapMatrix 0
    rw [map_mul,map_mul,map_zero]
    exact (smul_eq_zero.mp ((smul_eq_zero.mp q).resolve_left b)).resolve_left b
  apply jj
  have d' := congrArg (red p).mapMatrix k
  rw [map_mul,map_mul,show (red p).mapMatrix Uᵀ=((red p).mapMatrix U)ᵀ from rfl,y,map_zero] at d'
  exact d'

theorem bounded (a : Check p S T) (t : ∀ i j, (i,j)∉S → T i j=0)
    (h : Gauge.Plane.Pole.Sample S D) : EdIntegral D := by
  intro U X c b
  by_contra e
  obtain ⟨f⟩ := complex_model
  have y := (Series.transport f _ _).mp c
  have z : X≠0 := by rintro rfl; exact e (fun _ _ _ _ => rfl)
  obtain ⟨q,l,n⟩ := leading z
  have k : q<0 := lt_of_not_ge fun u => e (l.mono u)
  have u := transpose_branch c
  have r := orth_critical c b.1 l
  have w := orth_critical u b.1.tr l.tr
  rw [b.2] at r
  rw [part_transpose,part_transpose,b.2] at w
  have i : central 0 (part q X) := by
    refine ⟨infinity_critical c b.1 l k,?_⟩
    rw [transpose_zero,← part_transpose]
    exact infinity_critical u b.1.tr l.tr k
  have off (i j) (v : (i,j)∈S) : part q X i j=0 := by
    obtain ⟨δ,s⟩ := h.diff v
    have o := critical_perpendicular y l k.ne b.1 δ
    rwa [b.2,s,pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at o
  obtain ⟨f₁,f₂,f₃⟩ := transfer a t h (from_direction i r w off) n
  obtain ⟨v,g,o⟩ := regular f₁ f₂ i
  apply f₃
  simpa only [b.2] using necessary (of_critical c b.1) l rfl k v g o

theorem length (a : Check p S T) (t : ∀ i j, (i,j)∉S → T i j=0)
    (h : Gauge.Plane.Pole.Sample S D) :
    Module.Finite ℂ (AlgebraAt D) ∧ Module.finrank ℂ (AlgebraAt D)=edDegree m := by
  have b : EdIntegral D := bounded a t h
  have f := sample_finite h b
  exact ⟨finite_length f,finite_specialization f b⟩

end SP03.Series.Polar.Chart
end
