module
public import SP03.SmallPeriod

/-! A necessary inhomogeneous linear test at every simple pole value.
This test needs no nonsingularity of the homogeneous cone. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Ray Matrix Polynomial
open scoped Polynomial.Bivariate
variable {m : ℕ} {U : ComplexMat m} {P : ℂ[X][Y]}

abbrev scaledPole {U : ComplexMat m} (x : Escaping U) := scale (flipJ x.val.val)

theorem branch_one (x : Escaping U) : Branch U (scaledPole x) 1 := by
  have v := to_branch (X:=flipJ x.val.val) (U:=U)
    (by rw [flip_flip]; exact x.val.property) 1
  rw [show (1:F) • scaledPole x=scaledPole x by
    ext i j : 1; exact one_mul _] at v
  exact v

theorem any_cone (a : AlgebraicIndependent ℚ (flat U)) (x : Escaping U) :
    Both U (headPole x) 0 0 :=
  cone_point (branch_one x) (leading_pole a x) At.one

theorem fixed_exponents {x : Entire U} (t : Support 1 x.val) {q : ℚ}
    (u : -1<q) (v : q<1) : part q x.val=0 := by
  ext i j
  change (x.val i j).coeff q=0
  by_contra h
  obtain ⟨k,p⟩ := t i j q h
  norm_num at p
  have pos : (0:ℚ)<k := by linarith
  have lt : (k:ℚ)<1 := by linarith
  have k1 : 0<k := by exact_mod_cast pos
  have k2 : k<1 := by exact_mod_cast lt
  omega

theorem second_part (a : AlgebraicIndependent ℚ (flat U)) (x : Escaping U)
    (t : Support 1 x.val.val) :
    initial 2 (scaledPole x-datum (headPole x)) (part 2 (scaledPole x)) := by
  have h := leading_pole a x
  refine ⟨low_iff.mpr ?_,by rw [part_sub,data_off (by norm_num),sub_zero]⟩
  intro q l
  rcases lt_trichotomy q 0 with k|k|k
  · exact low_iff.mp (h.1.sub (datum_low _)) _ k
  · rw [k,part_sub,part_data,h.2,sub_self]
  rw [part_sub,data_off k.ne',sub_zero,scaledPole,← sub_add_cancel q 1,part_shift,part_flip_all,
    fixed_exponents (x:=x.val) t (by linarith) (by linarith)]
  simp [flipJ]

theorem fixed_jet (a : AlgebraicIndependent ℚ (flat U)) (x : Escaping U)
    (t : Support 1 x.val.val) :
    Tangent U (headPole x) (part 2 (scaledPole x)) 1 1 := by
  have g := tangent (branch_one x) (constant_branch (any_cone a x))
    (leading_pole a x) (initial.const _) At.one (At.zero 0)
    (second_part a x t) (e:=1) (by rw [sub_zero,mul_one]; exact At.twice)
  rwa [add_zero,mul_one] at g

theorem jet_or_multiple (a : AlgebraicIndependent ℚ (flat U)) (b : Realizes U P)
    (x : Escaping U) :
    Tangent U (headPole x) (part 2 (scaledPole x)) 1 1 ∨
      2 ≤ rootMultiplicity (price x.val) (P.map (evalRingHom 0)) := by
  obtain ⟨e,p,l,r⟩ := price_period a b x.val
  by_cases z : e=1
  · exact Or.inl (fixed_jet a x ((r 1).mpr (by rw [z])))
  right
  omega

end SP03.Series.Small
end
