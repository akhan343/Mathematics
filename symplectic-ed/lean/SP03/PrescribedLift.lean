module
public import SP03.QuadraticCorrection

/-! The coefficient-field correction does not change the transverse jet. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {H T K P Q U Z V R S : ComplexMat m} {A B : Mat m F}

theorem projected_zero (h : Cut H P) (g : Cut (sharp H) Q)
    (a : low 1 (A-datum H)) (b : low 0 B) (e : A*B*A=A) :
    compress P Q (part 1 A)=0 := by
  have z : Q*H=0 := by simpa using g.reverse
  have i : low 1 (datum Q*A) := by
    have k := (datum_low Q).left a
    rwa [Matrix.mul_sub,← data_mul,z,data_nil,sub_zero] at k
  have j : low 1 (A*datum P) := by
    have k := a.right (datum_low P)
    rwa [Matrix.sub_mul,← data_mul,h.zero,data_nil,sub_zero] at k
  have k := low_iff.mp ((i.right b).mul j) 1 (by norm_num)
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc B,← Matrix.mul_assoc A,← Matrix.mul_assoc A,e,
    left_part (datum_low Q) j,part_data] at k
  have p := right_part a (datum_low P)
  rw [Matrix.sub_mul,← data_mul,h.zero,data_nil,sub_zero,part_sub,data_off one_ne_zero,
    sub_zero,part_data] at p
  rwa [p,← Matrix.mul_assoc] at k

theorem projected_jet (a : ConeStep H A 1) (h : Cut H P) (g : Cut (sharp H) Q)
    (u : Q*T=T) (v : T*P=T) {M N : Mat m F} (t : over T M) (r : low 0 N)
    (k : low 0 B) {D : Mat m F} (e : D*B*D=D) (f : A = D + scale (M+scale N)) :
    compress P Q (part 1 A)=T := by
  have w := (t.1.add r.scaled).scale'
  rw [zero_add] at w
  have z := a.order.sub w
  rw [f,show D+scale (M+scale N)-datum H-scale (M+scale N)=D-datum H by abel] at z
  have b := projected_zero h g z k e
  have p : part 1 (scale (M+scale N))=T := by
    rw [show (1:ℚ)=0+1 by norm_num,part_shift,part_add,t.2,r.drops,add_zero]
  rw [f,part_add,p,compress,Matrix.mul_add,Matrix.add_mul,u,v,show Q*part 1 D*P=0 from b,zero_add]

theorem prepared_lift (a : AlgebraicIndependent ℚ (flat U))
    (j : DualPair (flipJ Z) K) (p : complement (flipJ Z) K=P)
    (q : complement (sharp (flipJ Z)) (sharp K)=Q)
    (u : TransverseSolution P Q (U-Z) T)
    (d : Correction (flipJ Z) T K (U-Z) R S) :
    ∃ x : Above U Z, transverse P Q x=T := by
  have b := u.bridge j p q
  obtain ⟨f,h,l⟩ := straighten a (flipJ T+R) (flipJ K+S)
  obtain ⟨X,t,y⟩ := (d.map f).solve (b.map f) parameter nonzero
  rw [map_flip,flip_flip,← map_flip,← map_flip] at y
  have z : scale X = f.mapMatrix Z + scale (f.mapMatrix (flipJ T) +
      scale (f.mapMatrix (flipJ K))) := y
  have r : input U X = f.mapMatrix (U-Z) + scale (f.mapMatrix R + scale (f.mapMatrix S)) := by
    rw [input,← l,z,map_sub,map_add,map_add]
    have add (L M : Mat m F) : scale (L+M) = scale L + scale M := by
      ext i j : 1
      exact mul_add parameter (L i j) (M i j)
    simp only [add]
    abel
  have cr : critical (rescaled U) X := by
    apply (input_linear nonzero (datum U) X).mpr
    change linearCrit (input U X) X
    rw [r]
    exact t
  have lim : limit X=Z := by
    rw [limit,z,part_add,(h _).2,((h _).1.add (h _).1.scaled).drops,add_zero]
  let x : Above U Z := ⟨X,cr,lim⟩
  have hh := j.cut
  have gg := j.adj.cut
  rw [p] at hh
  rw [q] at gg
  have e : f.mapMatrix (flipJ Z)*f.mapMatrix (sharp K)*f.mapMatrix (flipJ Z) =
      f.mapMatrix (flipJ Z) := by rw [← map_mul,← map_mul,j.right]
  refine ⟨x,projected_jet (step_at a x) hh gg u.left u.right (h T) (h K).1 (h _).1 e ?_⟩
  change flipJ (scale X) = _
  rw [z,map_flip,map_flip,map_flip,scale,scale,flip_add,flip_smul,flip_add,flip_smul,
    flip_flip,flip_flip]
  rfl

theorem transverse_surjective (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (j : DualPair (flipJ Z) K) (p : complement (flipJ Z) K=P)
    (q : complement (sharp (flipJ Z)) (sharp K)=Q)
    (u : TransverseSolution P Q (U-Z) T) :
    ∃ x : Above U Z, transverse P Q x=T :=
  prepared_lift a j p q u (correction u (central_normal c) j p q)

end SP03.Series
end
