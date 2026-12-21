module
public import SP03.DiagLossInitial
public import SP03.FourSplitFullCensus

/-! Escaping roots and regular roots at special data contribute disjointly. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}

abbrev SimpleRoots (D : ComplexMat m) :=
  {X // critical D X ∧ Function.Injective (linOp D X)}

theorem simpleAt (h : over D U) (c : critical D V) (t : Function.Injective (linOp D V)) :
    SimpleAt (eqs U) V (linOp D V) := by
  refine ⟨?_,?_,⟨t,LinearMap.surjective_of_injective t⟩⟩
  · intro X x
    obtain ⟨A,a,b⟩ := integral_represent h.1
    obtain ⟨B,r,s⟩ := integral_represent x.1
    have u : integral.subtype.mapMatrix A = U := a
    have z : integral.subtype.mapMatrix B = X := r
    have w : reduction.mapMatrix A=D := b.trans h.2
    have y : reduction.mapMatrix B=V := s.trans x.2
    rw [← u,← z,← eqs_map]
    refine ⟨fun i j => nonneg ((eqs A B) i j).property,?_⟩
    change reduction.mapMatrix (eqs A B)=0
    rw [eqs_map,w,y,← complex_equations]
    exact c
  intro X Y x y q _ w
  have e : eqs U X - eqs U Y = ((X-Y)ᵀ*std m F*X + Yᵀ*std m F*(X-Y)) +
      (((U-Y)ᵀ*(X-Y)*std m F-(X-Y)ᵀ*X*std m F) +
       ((U-Y)ᵀ*(X-Y)*std m F-(X-Y)ᵀ*X*std m F)ᵀ) := by
    simp only [eqs,std,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [e,part_add,part_add,part_add,right_part (w.tr.right jlow) x.1,right_part w.tr jlow,
    left_part (y.1.tr.right jlow) w,right_part y.1.tr jlow,part_transpose,part_transpose,
    part_transpose,part_sub q (_ * _) _,right_part ((h.1.sub y.1).tr.left w) jlow,
    right_part (w.tr.right x.1) jlow,right_part w.tr x.1,left_part (h.1.sub y.1).tr w,
    jpart,part_transpose,part_sub 0 U Y,h.2,x.2,y.2]
  rfl

theorem lift_regular (h : over D U) (X : SimpleRoots D) :
    ∃ Y : Bdd U, part 0 Y.val.val = X.val := by
  obtain ⟨Y,⟨e,t⟩,_⟩ := (simpleAt h X.property.1 X.property.2).lift
  have c : critical U Y := by
    obtain ⟨g⟩ := complex_model
    rw [Series.transport g U Y,complex_equations]
    exact (eqs_map g.toRingHom U Y).symm.trans (by rw [t,map_zero])
  exact ⟨⟨⟨Y,c⟩,e.1⟩,e.2⟩

theorem regular_add_poles (h : over D U) {g : F ≃+* ℂ}
    (a : AlgebraicIndependent ℚ (flat (g.mapMatrix U))) :
    Finite (SimpleRoots D) ∧ Nat.card (SimpleRoots D) + Nat.card (Esc U) ≤ edDegree m := by
  classical
  obtain ⟨e⟩ := independent_equiv a
  let := Finite.of_equiv _ e.symm
  choose Y y using lift_regular h
  have i : Function.Injective Y := by
    intro X Z t
    apply Subtype.ext
    rw [← y,← y,t]
  let := Finite.of_injective Y i
  refine ⟨inferInstance,?_⟩
  have k := Nat.card_congr ((Equiv.sumCompl (fun Z : Solutions U => low 0 Z.val)).trans e)
  rw [Nat.card_sum,Nat.card_fin] at k
  exact (Nat.add_le_add_right (Nat.card_le_card_of_injective _ i) _).trans_eq k

theorem strict_regular (b : ¬EdIntegral D) :
    Nat.card (SimpleRoots D) < edDegree m := by
  unfold EdIntegral at b
  push Not at b
  obtain ⟨_,_,c,h,v⟩ := b
  obtain ⟨g⟩ := complex_model
  obtain ⟨W,X,u,a,w,k⟩ := generic_pole g c h v
  obtain ⟨e⟩ := independent_equiv a
  let := Finite.of_equiv _ e.symm
  let : Nonempty (Esc W) := ⟨⟨⟨X,u⟩,k⟩⟩
  exact (Nat.lt_add_of_pos_right (Nat.card_pos (α:=Esc W))).trans_le (regular_add_poles w a).2

open Triple.FourSplit
variable {d : Idx 4 → ℂ}

theorem reg_bound (b : ¬EdIntegral (diagonal d)) :
    Nat.card (Reg d) < edDegree 4 := strict_regular b

theorem rank_four (a : AlgebraicIndependent ℚ d) (b : ¬EdIntegral (diagonal d)) :
    7874 ≤ edDegree 4 ∧ Nat.card (Reg d) + 2 ≤ edDegree 4 ∧
    (GenericCount 4 31392 → Census32.units d ≤ 750 ∧ 32 ≤ Census32.deficit d) := by
  have h := reg_bound b
  have k := (reg_bounds a).1
  have t := Census32.thirty_two a
  obtain ⟨n,y⟩ := degree_even (m:=4) (by decide)
  rw [generic_iff_degree]
  unfold Census32.deficit
  omega

theorem packet_bound (a : AlgebraicIndependent ℚ d) (b : ¬EdIntegral (diagonal d))
    (g : GenericCount 4 31392) (u : 8 ≤ Census32.U d)
    (v : 27 ≤ Census32.V d) (w : 20 ≤ Census32.W d) :
    Census32.Z d ≤ 326 := by
  have k := ((rank_four a b).2.2 g).1
  unfold Census32.units at k
  omega

end SP03.Series.DiagonalLoss
end
