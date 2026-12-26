module
public import SP03.SymCompressRows
public import SP03.RecycleRows

/-! A rank test for the three negative signs in 32 coordinates. A common
relation space works for two consecutive increments. Relations can be
ordinary multiples, recycled consequences or separately certified rows. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress Window MvPolynomial Module

set_option maxHeartbeats 2000000
variable {x : Params} (c : Chart (data x)) {d h : ℕ}
abbrev Rows32 := Space (Reduced 4) ℂ

def valid (R : Rows32) := R ≤ LinearMap.ker (read c).toLinearMap

theorem span_image {R B : Rows32} (z : valid c R) (b : sector c d ≤ B ⊔ R) :
    jointAt x d ≤ B.map (read c).toLinearMap := by
  rw [← sector_image c]
  rintro _ ⟨p,k,rfl⟩
  obtain ⟨q,u,v,hv,e⟩ := Submodule.mem_sup.mp (b k)
  exact ⟨q,u,show read c q = read c p by rw [← e,map_add,show read c v = 0 from z hv,add_zero]⟩

theorem gain_bound (a : AlgebraicIndependent ℚ x) {R : Rows32} [Module.Finite ℂ R]
    (z : valid c R) (d : ℕ) : finrank ℂ (jointAt x d) ≤ gain (sector c d) R := by
  let := (length a).1
  obtain ⟨B,t,_,r,b⟩ := agreement (le_refl (sector c d)) (le_refl R) rfl
  let : Module.Finite ℂ B := Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp (finite_sector c d)).of_le t)
  exact (Submodule.finrank_mono (span_image c z r)).trans ((Submodule.finrank_map_le _ _).trans b.le)

theorem gain_upper (a : AlgebraicIndependent ℚ x) {R : Rows32} [Module.Finite ℂ R]
    (z : valid c R) (g : gain (sector c (d+2)) R = gain (sector c d) R) :
    finrank ℂ (joint x) ≤ gain (sector c d) R := by
  let := (length a).1
  obtain ⟨B,t,_,r,_⟩ := agreement (mono_sector c (Nat.le_add_right d 2)) (le_refl R) g
  have q : jointAt x (d+2) ≤ jointAt x d :=
    (span_image c z r).trans ((Submodule.map_mono t).trans (sector_image c d).le)
  rw [border a (Submodule.finrank_mono q)]
  exact gain_bound c a z d

theorem gain_exact (a : AlgebraicIndependent ℚ x) {R : Rows32} [Module.Finite ℂ R]
    (z : valid c R) (k : sector c d ⊓ LinearMap.ker (read c).toLinearMap ≤ R) :
    gain (sector c d) R = finrank ℂ (jointAt x d) := by
  let := (length a).1
  obtain ⟨B,t,u,r⟩ := piece (sector c d) (LinearMap.ker (read c).toLinearMap)
  have v : sector c d ≤ B ⊔ R := r.ge.trans (sup_le_sup le_rfl k)
  apply le_antisymm _ (gain_bound c a z d)
  rw [of_span t (u.mono_right z) v]
  let f := ((read c).toLinearMap.comp B.subtype).codRestrict (jointAt x d)
    (fun p => (sector_image c d).le ⟨p.val,t p.property,rfl⟩)
  have j : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    exact Subtype.ext (Submodule.disjoint_def.mp u p.val p.property
      (show read c p.val = 0 from congrArg Subtype.val hp))
  exact LinearMap.finrank_le_finrank_of_injective j

def score32 (d h : ℕ) := gain (sector c d) (projectedRows c h)

theorem homogeneous (h : ℕ) : score32 c (2+h) h =
    finrank ℂ (sector c (2+h)) - finrank ℂ (projectedRows c h) := by
  rw [score32,gain,sup_eq_left.mpr (projectedRows_le c h)]

theorem filtered_bound (a : AlgebraicIndependent ℚ x) (h : ℕ) :
    finrank ℂ (jointAt x (2+h)) ≤
      finrank ℂ (sector c (2+h)) - finrank ℂ (projectedRows c h) := by
  rw [← homogeneous]
  exact gain_bound c a (projectedRows_zero c h) _

theorem test (a : AlgebraicIndependent ℚ x)
    (g : score32 c (d+2) h = score32 c d h) (b : score32 c d h ≤ 3652) :
    GenericCount 4 31392 :=
  (exact_iff_joint a).mpr ((gain_upper c a (projectedRows_zero c h) g).trans b)

theorem eventually_exact32 (a : AlgebraicIndependent ℚ x) (d : ℕ) :
    ∃ h₀, ∀ h ≥ h₀, score32 c d h = finrank ℂ (jointAt x d) := by
  have fg : (sector c d ⊓ LinearMap.ker (read c).toLinearMap).FG :=
    (Module.Finite.iff_fg.mp (finite_sector c d)).of_le inf_le_left
  obtain ⟨h₀,s⟩ := Window.truncate (f:=rows (quadrics c)) (increasing _) fg
    (by rw [rows_all,quad_relations]; exact inf_le_right)
  refine ⟨h₀,fun h k => gain_exact c a (projectedRows_zero c h) ?_⟩
  intro p hp
  obtain ⟨q,_,e⟩ := hp.1
  have v : project32 c p ∈ projectedRows c h := ⟨p,increasing _ k (s hp),rfl⟩
  rw [← e,project32_twice,e] at v
  simpa only [inv_smul_smul₀ (by norm_num : (8:ℂ) ≠ 0)] using
    (projectedRows c h).smul_mem (8:ℂ)⁻¹ v

theorem cutoff32 (a : AlgebraicIndependent ℚ x) :
    GenericCount 4 31392 ↔ ∃ h, score32 c 32 h ≤ 3652 := by
  have eq : jointAt x 32 = joint x := by rw [jointAt,through_all a,top_inf_eq]
  rw [exact_iff_joint a,← eq]
  constructor
  · intro g
    obtain ⟨h,v⟩ := eventually_exact32 c a 32
    exact ⟨h,(v _ le_rfl).le.trans g⟩
  rintro ⟨h,g⟩
  exact (gain_bound c a (projectedRows_zero c h) _).trans g

def recycledRows (s h : ℕ) := (recycle (quadrics c) s h).map (project32 c)

theorem recycled_zero (s h : ℕ) : valid c (recycledRows c s h) := by
  rintro _ ⟨p,hp,rfl⟩
  have k := recycle_valid (quadrics c) s h hp
  rw [quad_relations] at k
  change read c p = 0 at k
  change read c (project32 c p) = 0
  simp only [read_project,k,anti,map_zero,sub_zero]

theorem recycled_le (s h : ℕ) : recycledRows c (s+1) h ≤ sector c (s+1+1) :=
  Submodule.map_mono (recycle_bound _ _ _ ((row_degree (quad_degree c) 0).trans
    (increasing _ (by omega : 2+0 ≤ s+1+1))))

instance finite_recycled (s h : ℕ) : Module.Finite ℂ (recycledRows c (s+1) h) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp (finite_sector c _)).of_le
    (recycled_le c s h))

theorem recycled_test (a : AlgebraicIndependent ℚ x) (s h : ℕ)
    (g : gain (sector c (d+2)) (recycledRows c (s+1) h) =
         gain (sector c d) (recycledRows c (s+1) h))
    (b : gain (sector c d) (recycledRows c (s+1) h) ≤ 3652) :
    GenericCount 4 31392 :=
  (exact_iff_joint a).mpr ((gain_upper c a (recycled_zero c (s+1) h) g).trans b)

#print axioms filtered_bound
#print axioms test
#print axioms cutoff32
#print axioms recycled_test

end SP03.SymmetricCut.Compressed
end
