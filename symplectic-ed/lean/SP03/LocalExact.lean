module
public import SP03.Prepared

/-! Exact multiplicity of every marked rank-one central point. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix HahnSeries
variable {m : ℕ} {U Z : ComplexMat m}

theorem straighten (a : AlgebraicIndependent ℚ (flat U)) (V W : ComplexMat m) :
    ∃ f : ℂ →+* F, (∀ A : ComplexMat m, over A (f.mapMatrix A)) ∧
      f.mapMatrix U + scale (f.mapMatrix V + scale (f.mapMatrix W)) = datum U := by
  obtain ⟨g,h,k⟩ := Jet.correct (flat U) (flat V) (flat W) a
  let e := ofPowerSeries ℚ ℂ
  let f := e.comp g
  refine ⟨f,fun A => ⟨?_,?_⟩,?_⟩
  · intro i j r l
    change (ofPowerSeries ℚ ℂ _).coeff r = 0
    rw [ofPowerSeries_apply]
    apply embDomain_notin_image_support
    rintro ⟨n,_,rfl⟩
    exact (Nat.cast_nonneg n : (0:ℚ) ≤ n).not_gt l
  · ext i j
    have t := ofPowerSeries_apply_coeff (Γ:=ℚ) (g (A i j)) 0
    rw [Nat.cast_zero,PowerSeries.coeff_zero_eq_constantCoeff_apply,h] at t
    exact t
  · ext i j : 1
    have t := congrArg (ofPowerSeries ℚ ℂ) (k (i,j))
    rw [map_add,map_mul,map_add,map_mul,ofPowerSeries_X,ofPowerSeries_C] at t
    exact t

theorem make_branch (a : AlgebraicIndependent ℚ (flat U)) (z : CentreOne U)
    {B : ComplexMat m} (b : IsRoot (U-z.val) B) :
    ∃ X, critical (rescaled U) X ∧ limit X = z.val ∧ part 0 (multiplier U X) = B := by
  obtain ⟨_,_,s⟩ := frame_exists (residual_split a z)
  obtain ⟨p,q⟩ := (central_small z.property.2).mp z.property.1
  obtain ⟨T,K,P,c,t,u,kp,e⟩ := complete_one s b z.property.2 p q
  obtain ⟨f,h,j⟩ := straighten a (flipJ T) (flipJ K + c • K)
  let W := trial parameter (f.mapMatrix z.val) (f.mapMatrix T) (f.mapMatrix K)
  let D := f.mapMatrix B + scale (f.mapMatrix (c • P))
  let X := flipJ W
  obtain ⟨w,d,g⟩ := mapped_trial f parameter nonzero t u kp e (sharp_self.mp b.1)
  rw [add_sub_cancel] at g
  have l : input U X = W*D := sub_eq_of_eq_add' (g.trans j).symm
  obtain ⟨cl,root⟩ := linear_back (W:=W) (B:=D) w d
  refine ⟨X,(input_linear nonzero (datum U) X).mpr ?_,?_,?_⟩
  · change linearCrit (input U X) X
    rw [l]
    exact cl
  · have x : scale X = f.mapMatrix z.val + scale (f.mapMatrix (flipJ T) + scale (f.mapMatrix (flipJ K))) := by
      rw [map_flip,map_flip]
      exact scaled_trial parameter nonzero _ _ _
    rw [limit,x,part_add,(h _).2,((h _).1.add (h _).1.scaled).drops,add_zero]
  · rw [multiplier,l]
    change part 0 (Pencil.Z (std m F) (W*D) (flipJ W)) = B
    rw [root,show D = _ from rfl,part_add,(h _).2,(h _).1.drops,add_zero]

theorem local_bijective (a : AlgebraicIndependent ℚ (flat U)) (z : CentreOne U) :
    Function.Bijective (recordRoot a z) := by
  refine ⟨(recordRoot a z).injective,?_⟩
  intro B
  obtain ⟨X,c,x,t⟩ := make_branch a z B.property
  exact ⟨⟨X,c,x⟩,Subtype.ext t⟩

theorem rank_one_lifts (a : AlgebraicIndependent ℚ (flat U)) (z : CentreOne U) :
    Nonempty (Above U z.val ≃ Fin (2^(m-1))) := by
  obtain ⟨_,_,s⟩ := frame_exists (residual_split a z)
  have n : z.val ≠ 0 := fun l => by simpa [l] using z.property.2
  obtain ⟨e⟩ := s.root_count ((central_small z.property.2).mp z.property.1).2 n
  exact ⟨(Equiv.ofBijective _ (local_bijective a z)).trans e⟩

theorem weight_one_exact (hm : 0 < m) : weight m 1 = m*2^m := by
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨g⟩ := central_one_independent a
  let z := g.symm ⟨0,by omega⟩
  obtain ⟨e⟩ := rank_one_lifts a z
  rw [weight_one a z,Nat.card_congr e,Nat.card_fin]
  conv => rhs; arg 2; rw [← Nat.sub_add_cancel hm,pow_succ]
  ring

theorem degree_two_strata (hm : 0 < m) :
    edDegree m = (m+1)*2^m + ∑ i : Fin (m-1), weight m (i.val+2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [(degree_by_rank _).2,Fin.sum_univ_succ,Fin.val_zero,zero_add,weight_one_exact hm,
    Nat.succ_sub_one]
  simp only [Fin.val_succ]
  ring

theorem four_three_weights (d : ℕ) :
    GenericCount 4 d ↔ d = 80 + weight 4 2 + weight 4 3 + weight 4 4 := by
  rw [rank_four_by_rank,weight_one_exact (by decide)]
  norm_num

end SP03.Series
end
