module
public import SP03.SparseFinite

/-! Lifting the right action of the symplectic form at a pole. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar
open Matrix Gauge.Plane.Pole
variable {m : ℕ} {U X V : Mat m F} {D W P Q : ComplexMat m} {q g : ℚ}

theorem right_unit (v : low 0 V) (u : part 0 V=1) (x : low 0 X) :
    ∃ R, low 0 R ∧ part 0 R=part 0 X ∧ R * V=X := by
  let T := LinearMap.mulRight F V
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro Y a
    by_contra n
    obtain ⟨p,y,h⟩ := leading n
    apply h
    rw [← Matrix.mul_one (part p Y),← u,← right_part y v,show Y*V=0 from a,part_zero]
  obtain ⟨R,r⟩ := (LinearMap.injective_iff_surjective.mp inj) X
  change R * V=X at r
  have b : low 0 R := by
    by_contra e
    have n : R≠0 := by rintro rfl; exact e (low_iff.mpr fun _ _ => part_zero _)
    obtain ⟨p,y,h⟩ := leading n
    have k : p<0 := lt_of_not_ge fun f => e (y.mono f)
    apply h
    rw [← Matrix.mul_one (part p R),← u,← right_part y v,r,low_iff.mp x _ k]
  exact ⟨R,b,by rw [← r,right_part b v,u,Matrix.mul_one],r⟩

theorem lower_shift (l : low q X) :
    ∃ Y, low 0 Y ∧ part 0 Y=part q X ∧
      Y=HahnSeries.single (-q) (1:ℂ) • X := by
  refine ⟨_,?_,?_,rfl⟩
  · intro i j r h
    change (HahnSeries.single (-q) (1:ℂ) * X i j).coeff r=0
    rw [HahnSeries.coeff_single_mul,l i j _ (by linarith),mul_zero]
  · ext i j
    change (HahnSeries.single (-q) (1:ℂ) * X i j).coeff 0=(X i j).coeff q
    rw [HahnSeries.coeff_single_mul,zero_sub,neg_neg,one_mul]


private theorem cancel_scale {K : Type} [Field K] {s : K} (n : s ≠ 0)
    {A B T L Z : Mat m K}
    (h : A*(s • B)*L*Z=s • B*T*L*Z) :
    A*B*L*Z=B*T*L*Z := by
  simp only [Matrix.mul_smul,Matrix.smul_mul] at h
  exact smul_right_injective (Mat m K) n h

theorem lift_action (l : low q X) (w : part q X=W) (a : W*P*W=W) :
    ∃ R, low 0 R ∧ part 0 R=W*std m ℂ*P ∧
      (X*std m F-R*X)*datum P*datum W=0 := by
  obtain ⟨Y,b,e,y⟩ := lower_shift l
  let M := datum (1 : ComplexMat m)+(Y-datum W)*datum P
  have z : part 0 M=1 := by
    simp only [M,part_add,right_part (b.sub (datum_low W)) (datum_low P),part_sub,e,w,
      part_data,sub_self,zero_mul,add_zero]
  obtain ⟨R,h,r,k⟩ := right_unit
    ((datum_low 1).add ((b.sub (datum_low W)).right (datum_low P))) z
    ((b.right jlow).right (datum_low P))
  rw [right_part (b.right jlow) (datum_low P),right_part b jlow,e,w,jpart,part_data] at r
  refine ⟨R,h,r,?_⟩
  have f : datum W*datum P*datum W=datum W := by
    change W.map HahnSeries.C * P.map HahnSeries.C * W.map HahnSeries.C = W.map HahnSeries.C
    rw [← Matrix.map_mul,← Matrix.map_mul,a]
  have o : datum (1 : ComplexMat m) = 1 := by simp [datum]
  have c : M*datum W=Y*datum P*datum W := by
    unfold M
    rw [Matrix.add_mul,o,Matrix.one_mul,Matrix.sub_mul,Matrix.sub_mul,f,add_sub_cancel]
  have d := congrArg (fun G => G*datum W) k
  change R*M*datum W=Y*std m F*datum P*datum W at d
  rw [Matrix.mul_assoc,c,← Matrix.mul_assoc,← Matrix.mul_assoc,y] at d
  let s : F := HahnSeries.single (-q) 1
  have n : s≠0 := HahnSeries.single_ne_zero one_ne_zero
  change R*(s • X)*datum P*datum W=s • X*std m F*datum P*datum W at d
  have t := cancel_scale n (A:=R) (B:=X) (T:=std m F) (L:=datum P) (Z:=datum W) d
  rw [Matrix.sub_mul,Matrix.sub_mul,t,sub_self]

end SP03.Series.Polar
end
