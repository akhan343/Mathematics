module
public import SP03.PolarTest

/-! A chart test at infinity that permits a nonempty projective zero set. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar.Chart
open Matrix Gauge.Plane.Pole
variable {m : ℕ} {W P H : ComplexMat m}

open Cut PrimeFiber PrimeLift
set_option maxHeartbeats 750000
variable {p : ℕ} [Fact p.Prime] {S : Set (Entry m)} {D : ComplexMat m}

theorem place (p : ℕ) [Fact p.Prime] (h : Gauge.Plane.Pole.Sample S D) (T : Mat m ℤ)
    (t : ∀ i j, (i,j)∉S → T i j=0) :
    ∃ (g : ℂ ≃+* ℂ_[p]) (U : Mat m (O p)),
      g.toRingHom.mapMatrix D=(inc p).mapMatrix U ∧ (red p).mapMatrix U=liftZ T (k p) := by
  classical
  obtain ⟨e⟩ := complex_iso p
  let x (i : S) := flat D i.val
  choose n r using fun i => Triple.shrink (e.symm (x i))
  let y (i : S) : O p := ⟨(p:ℂ_[p])^(n i)*e.symm (x i),(mem_iff _).mpr (r i).le⟩
  let z (i : S) := (T i.val.1 i.val.2 : O p)+y i
  have a : AlgebraicIndependent ℚ (fun i => e (inc p (z i))) := by
    apply Matching.dense_data h.independent
    intro δ v i
    have formula : e (inc p (y i))=(p:ℂ)^(n i)*x i := by
      change e ((p:ℂ_[p])^(n i)*e.symm (x i))=_
      rw [map_mul,map_pow,map_natCast,e.apply_symm_apply]
    have d := v i
    have nn (k : ℕ) : δ (k:ℂ)=0 := by
      rw [← map_natCast (algebraMap ℚ ℂ) k,Derivation.map_algebraMap]
    have zz (k : ℤ) : δ (k:ℂ)=0 := by
      rw [← map_intCast (algebraMap ℚ ℂ) k,Derivation.map_algebraMap]
    change δ (e (inc p ((T i.val.1 i.val.2 : O p)+y i)))=0 at d
    rw [map_add,map_add,map_intCast,map_intCast,formula,← Nat.cast_pow,map_add,
      Derivation.leibniz,zz,nn,smul_zero,add_zero,zero_add,smul_eq_mul] at d
    exact (mul_eq_zero.mp d).resolve_left
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  obtain ⟨f,b⟩ := conjugate h.independent a
  let U : Mat m (O p) := of fun i j => if u : (i,j)∈S then z ⟨(i,j),u⟩ else 0
  refine ⟨f.trans e.symm,U,?_,?_⟩
  · ext i j
    change e.symm (f (D i j)) = inc p (if u : (i,j)∈S then z ⟨(i,j),u⟩ else 0)
    by_cases u : (i,j)∈S
    · have k : f (D i j)=e (inc p (z ⟨(i,j),u⟩)) := b ⟨_,u⟩
      rw [k,e.symm_apply_apply,dite_eq_left u]
    rw [dite_eq_right u,h.off _ _ u,map_zero,map_zero,map_zero]
  ext i j
  change red p (if u : (i,j)∈S then z ⟨(i,j),u⟩ else 0)=(T i j:k p)
  by_cases u : (i,j)∈S
  · have d : red p (y ⟨(i,j),u⟩)=0 := (small _).mpr (r _)
    rw [dite_eq_left u]
    unfold z
    rw [map_add,map_intCast,d,add_zero]
  rw [dite_eq_right u,map_zero,t _ _ u,Int.cast_zero]

theorem separate {B : Mat m (O p)} (g : ℂ ≃+* ℂ_[p]) {x : ℂ_[p]} (u : x≠0)
    (e : g.toRingHom.mapMatrix W=x • (inc p).mapMatrix B)
    (a : Clean ((red p).mapMatrix B)) : Clean W := by
  constructor
  · have k : (red p) B.toBlocks₁₁.det ≠ 0 := by rw [RingHom.map_det]; exact a.minor
    have d : (inc p) B.toBlocks₁₁.det ≠ 0 :=
      by
        have inj : Function.Injective (inc p) := Subtype.val_injective
        exact fun h => k (by rw [inj (h.trans (map_zero (inc p)).symm),map_zero])
    have he : g.toRingHom.mapMatrix W.toBlocks₁₁=x • (inc p).mapMatrix B.toBlocks₁₁ :=
      congrArg Matrix.toBlocks₁₁ e
    intro bad
    have v : g.toRingHom W.toBlocks₁₁.det = 0 := by rw [bad,map_zero]
    rw [RingHom.map_det,he,det_smul,← RingHom.map_det] at v
    exact mul_ne_zero (pow_ne_zero _ u) d v
  intro A h
  by_contra n
  have ng : g.toRingHom.mapMatrix A ≠ 0 :=
    fun y => n (Matrix.map_injective g.injective (y.trans (map_zero g.toRingHom.mapMatrix).symm))
  obtain ⟨i,j,H,v,t,z⟩ := PrimeFiber.normalize ng
  have f := h.map g.toRingHom
  rw [z,e] at f
  have l := reflect_kernel (f:=inc p) Subtype.val_injective (cancel u v f)
  have r : red p (H i j) = 0 := congrArg (fun M => M i j) (a.trivial _ (l.map (red p)))
  rw [t,map_one] at r
  exact one_ne_zero r

end SP03.Series.Polar.Chart
end
