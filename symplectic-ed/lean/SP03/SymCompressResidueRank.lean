module
public import SP03.SymCompressResidue

/-! A rank-only form of the 32-variable special-fiber test. The first comparison
uses the full word spaces because the two-degree argument for independent
complex parameters need not hold for specialized data. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Residue
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Place Window

set_option maxHeartbeats 2000000
variable {K : Type} [Field K] {x : Label → K} (c : Chart (data x)) {n d : ℕ}
abbrev W (K : Type) [Field K] := words (Reduced 4) K
def projected (d : ℕ) := (W K d).map (project c)

theorem span_list (B : Space (Reduced 4) K) [Module.Finite K B] (b : finrank K B ≤ n) :
    ∃ w : Fin n → S K, Submodule.span K (Set.range w) = B := by
  let e := Module.finBasis K B
  let w (i : Fin n) : S K := if h : i.val < finrank K B then e ⟨i.val,h⟩ else 0
  refine ⟨w,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    unfold w
    split
    · exact Subtype.property _
    exact B.zero_mem
  intro p hp
  obtain ⟨y,rfl⟩ := e.mem_submodule_iff'.mp hp
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨i.castLE b,by simp [w]⟩

theorem test_with_cover (two : IsUnit (2:K))
    {R : Space (Reduced 4) K} [Module.Finite K R]
    (z : R ≤ LinearMap.ker (read c).toLinearMap)
    (cover : W K (d+1) ≤ W K d ⊔ R)
    (bound : gain (projected c d) R ≤ n) : RankAtMost (data x) n := by
  let : Module.Finite K (W K d) := Module.Finite.iff_fg.mpr (fg_words _)
  let : Module.Finite K (projected c d) := Module.Finite.iff_fg.mpr ((fg_words _).map _)
  obtain ⟨C,l,_,r,s⟩ := agreement (le_refl (projected c d)) (le_refl R) rfl
  let : Module.Finite K C := Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp (inferInstance : Module.Finite K (projected c d))).of_le l)
  obtain ⟨b,hb⟩ := span_list (W K d) le_rfl
  obtain ⟨w,hw⟩ := span_list C (s.le.trans bound)
  have v (j) : b j ∈ W K d := hb ▸ (Submodule.subset_span (R:=K) (Set.mem_range_self j))
  apply finite_test c two b w z
  · rw [hb]; exact Submodule.mem_sup_left (one_word _)
  · intro i j
    rw [hb]; exact cover (times (v j) i)
  intro j
  rw [hw]
  exact r ⟨b j,v j,rfl⟩

theorem rank_test (two : IsUnit (2:K))
    {R : Space (Reduced 4) K} [Module.Finite K R]
    (z : R ≤ LinearMap.ker (read c).toLinearMap)
    (stop : gain (W K (d+1)) R = gain (W K d) R)
    (bound : gain (projected c d) R ≤ n) : RankAtMost (data x) n := by
  let : Module.Finite K (W K (d+1)) := Module.Finite.iff_fg.mpr (fg_words _)
  obtain ⟨B,l,_,k,_⟩ := agreement
    (show W K d ≤ W K (d+1) from increasing _ (Nat.le_succ d)) (le_refl R) stop
  exact test_with_cover c two z (k.trans (sup_le_sup l le_rfl)) bound

theorem recycled_rank (two : IsUnit (2:K)) (s h : ℕ)
    (stop : gain (W K (d+1)) (recycle (quad c) s h) = gain (W K d) (recycle (quad c) s h))
    (bound : gain (projected c d) (recycle (quad c) s h) ≤ n) : RankAtMost (data x) n := by
  have fg : (recycle (quad c) s h).FG := by
    clear stop bound
    induction h with
    | zero => exact fg_rows 0
    | succ h ih =>
      exact ih.sup (fg_steps (ih.of_le inf_le_left) 1)
  let : Module.Finite K (recycle (quad c) s h) := Module.Finite.iff_fg.mpr fg
  exact rank_test c two ((recycle_valid _ _ _).trans (quad_zero c two)) stop bound

theorem ordinary_rank (two : IsUnit (2:K)) (h : ℕ)
    (stop : gain (W K (d+1)) (rows (quad c) h) = gain (W K d) (rows (quad c) h))
    (bound : gain (projected c d) (rows (quad c) h) ≤ n) : RankAtMost (data x) n := by
  let : Module.Finite K (rows (quad c) h) := Module.Finite.iff_fg.mpr (fg_rows _)
  exact rank_test c two ((rows_le _ _).trans (quad_zero c two)) stop bound

#print axioms test_with_cover
#print axioms rank_test
#print axioms recycled_rank
#print axioms ordinary_rank

end SP03.SymmetricCut.Compressed.Residue
end
