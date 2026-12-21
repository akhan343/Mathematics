module
public import SP03.SmallerData

/-! Every central point of limiting rank r has exactly 2^(m-r) lifts. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m n : ℕ} {U Z P Q H V : ComplexMat m} {G E : Rect m n ℂ}

theorem independent_linear (a : AlgebraicIndependent ℚ (flat U)) :
    Nonempty ({X // linearCrit U X} ≃ Fin (2^m)) := by
  obtain ⟨u,b,_,⟨t⟩⟩ := independent_on_open (generic_linear_count m)
  obtain ⟨f,h⟩ := conjugate a b
  have e : f.mapMatrix U=matrixOf u := Matrix.ext fun i j => h (i,j)
  refine ⟨(Equiv.subtypeEquiv f.mapMatrix.toEquiv ?_).trans t⟩
  intro X
  change linearCrit U X ↔ linearCrit (matrixOf u) (f.mapMatrix X)
  have k := transport f (X+U) X
  rw [map_add,e] at k
  simpa only [critical,add_sub_cancel_left,linearCrit] using k

theorem enlarge_adjoint (G E : Rect m n ℂ) (Y : ComplexMat n) :
    sharp (enlarge G E Y) = enlarge E G (sharp Y) := by
  change dag (G*Y*dag E)=E*dag Y*dag G
  rw [dag_mul,dag_mul,dag_sq,Matrix.mul_assoc]

theorem enlarge_mul (g : Embeds Q G) (E A : Rect m n ℂ) (Y W : ComplexMat n) :
    enlarge E G Y*enlarge G A W=enlarge E A (Y*W) := by
  unfold enlarge
  have t : dag G*(G*(W*dag A))=W*dag A := by rw [← Matrix.mul_assoc,g.small,Matrix.one_mul]
  simp only [Matrix.mul_assoc,t]

theorem enlarge_one (h : Embeds P E) : enlarge E E 1=P := by
  rw [enlarge,Matrix.mul_one,h.large]

theorem enlarge_injective (g : Embeds Q G) (h : Embeds P E) :
    Function.Injective (enlarge G E) :=
  Function.LeftInverse.injective (f:=enlarge G E) (g:=smaller G E) (shrink_expand g h)

theorem linear_in_frame (g : Embeds Q G) (h : Embeds P E) (V : ComplexMat m) (Y : ComplexMat n) :
    TransverseSolution P Q V (enlarge G E Y) ↔
    linearCrit (smaller G E V) (flipJ Y) := by
  have gram : sharp (enlarge G E Y)*enlarge G E Y=enlarge E E (sharp Y*Y) := by
    rw [enlarge_adjoint,enlarge_mul g]
  have rev : enlarge G E Y*sharp (enlarge G E Y)=enlarge G G (Y*sharp Y) := by
    rw [enlarge_adjoint,enlarge_mul h]
  have nor : (sharp (enlarge G E Y)*compress P Q V=sharp (compress P Q V)*enlarge G E Y)
      ↔ sharp Y*smaller G E V=sharp (smaller G E V)*Y := by
    rw [← expand_shrink g h,enlarge_adjoint,enlarge_adjoint,enlarge_mul g,enlarge_mul g,
      (enlarge_injective h h).eq_iff]
  constructor
  · intro t
    have s : Sp Y := sharp_sp.mpr ((enlarge_injective h h)
      (gram.symm.trans (t.gram.trans (enlarge_one h).symm)))
    exact linear_of_self (s:=(1:ℂ)) one_ne_zero s (by rw [one_smul]; exact nor.mp t.normal)
  · intro t
    have k := linear_forward t 1
    rw [one_smul,flip_flip] at k
    have u := sp_flip t.1
    rw [flip_flip,sharp_sp] at u
    exact ⟨by rw [enlarge,← Matrix.mul_assoc,← Matrix.mul_assoc,g.apply],
      by rw [enlarge,Matrix.mul_assoc,h.fix],by rw [gram,u,enlarge_one h],
      by rw [rev,mul_eq_one_comm.mp u,enlarge_one g],nor.mpr k⟩

theorem solutions_count (g : Embeds Q G) (h : Embeds P E)
    (a : AlgebraicIndependent ℚ (flat (smaller G E V))) :
    Nonempty (Solutions P Q V ≃ Fin (2^n)) := by
  let f : {X // linearCrit (smaller G E V) X} → Solutions P Q V := fun x =>
    ⟨enlarge G E (flipJ x.val),(linear_in_frame g h _ _).mpr (by rw [flip_flip]; exact x.property)⟩
  have b : Function.Bijective f := by
    constructor
    · intro x y e
      have l : flipJ x.val=flipJ y.val := enlarge_injective g h (congrArg Subtype.val e)
      exact Subtype.ext (by simpa using congrArg flipJ l)
    · intro t
      have k : enlarge G E (smaller G E t.val)=t.val := by
        rw [expand_shrink g h,compress,t.property.left,t.property.right]
      refine ⟨⟨_,(linear_in_frame g h V (smaller G E t.val)).mp (by rw [k]; exact t.property)⟩,
        Subtype.ext ?_⟩
      change enlarge G E (flipJ (flipJ _)) = _
      rw [flip_flip,k]
  obtain ⟨e⟩ := independent_linear a
  exact ⟨(Equiv.ofBijective f b).symm.trans e⟩

theorem lifts_exact (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z) :
    Nonempty (Above U Z ≃ Fin (2^(m-Z.rank))) := by
  obtain ⟨K,E,G,j,h,g⟩ := fixed_frames a c
  have l := smaller_independent a c j.cut j.adj.cut g h
  obtain ⟨e,_⟩ := transverse_bijection a c j rfl rfl
  obtain ⟨b⟩ := solutions_count g h l
  exact ⟨e.trans b⟩

end SP03.Series
end
