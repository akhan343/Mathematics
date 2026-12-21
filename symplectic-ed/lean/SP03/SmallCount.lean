module
public import SP03.SmallLift

/-! An exact branch count at both extreme Gram matrices along an independent ray. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix Pencil
variable {m : ℕ} {X : Mat m F} {U Z : ComplexMat m} {e : ℂ}

theorem height_linear : height U (flipJ Z) ↔ linearCrit U Z := by
  constructor
  · rintro ⟨s,h⟩
    have k := linear_of_self (s:=(1:ℂ)) one_ne_zero s (A:=U) (by rw [one_smul]; exact h)
    rwa [flip_flip] at k
  intro a
  have k := linear_forward a 1
  rw [one_smul] at k
  exact ⟨sp_flip a.1,k⟩

theorem flip_rot (Z : ComplexMat m) :
    rot (flipJ Z)=e • flipJ Z ↔ rot Z=e • Z := by
  have t : Function.Injective (flipJ (m:=m) (L:=ℂ)) :=
    Function.LeftInverse.injective flip_flip
  rw [← t.eq_iff (a:=rot Z),flip_smul,show flipJ (rot Z) = rot (flipJ Z) by
    simp [rot,flipJ,Matrix.mul_assoc,← Matrix.mul_assoc (std m ℂ) (std m ℂ)]]

theorem linear_residue (c : critical (scale (datum U)) X) (x : low 0 X)
    (h : rot (part 0 X)=e • part 0 X) : linearCrit (proj e U) (part 0 X) := by
  have y : over (flipJ (part 0 X)) (flipJ X) := ⟨x.flip,part_flip x⟩
  have k := (residue (U:=U) y).2
  have a : problem U (flipJ X)=0 := by
    rw [problem,equation_iff nonzero,flip_flip]; exact c
  rw [a,part_zero] at k
  exact height_linear.mp ((height_iff ((flip_rot _).mpr h)).mp k.symm)

theorem unique (s : e*e=1) (a : AlgebraicIndependent ℚ (flat U))
    (c : linearCrit (proj e U) Z) :
    rot Z=e • Z ∧ ∃! X, critical (scale (datum U)) X ∧ over Z X := by
  have k := height_linear.mpr c
  have r := (flip_rot _).mp (hrot s (projected_split s a) (proj_rot s _) k)
  obtain ⟨Y,⟨y,t⟩,v⟩ := lift s a k
  refine ⟨r,flipJ Y,⟨t,y.1.flip,by rw [part_flip y.1,y.2,flip_flip]⟩,?_⟩
  rintro W ⟨w,b⟩
  have i := v (flipJ W) ⟨⟨b.1.flip,by rw [part_flip b.1,b.2]⟩,by rw [flip_flip]; exact w⟩
  rw [← i,flip_flip]

abbrev Sector (U : ComplexMat m) (e : ℂ) := {X : Mat m F //
  critical (scale (datum U)) X ∧ low 0 X ∧ rot (part 0 X)=e • part 0 X}

def reduce (e : ℂ) (U : ComplexMat m) (x : Sector U e) :
    {Z // linearCrit (proj e U) Z} :=
  ⟨part 0 x.val,linear_residue x.property.1 x.property.2.1 x.property.2.2⟩

theorem bijective (s : e*e=1) (a : AlgebraicIndependent ℚ (flat U)) :
    Function.Bijective (reduce e U) := by
  constructor
  · rintro ⟨X,c,b,_⟩ ⟨Y,d,g,_⟩ h
    have k : part 0 X = part 0 Y := congrArg Subtype.val h
    apply Subtype.ext
    exact (unique s a (linear_residue c b ‹rot (part 0 X) = e • part 0 X›)).2.unique
      ⟨c,b,rfl⟩ ⟨d,g,k.symm⟩
  rintro ⟨Z,c⟩
  obtain ⟨r,h⟩ := unique s a c
  obtain ⟨X,d,b⟩ := h.exists
  exact ⟨⟨X,d,b.1,by rw [b.2,r]⟩,Subtype.ext b.2⟩

theorem sector_count (a : AlgebraicIndependent ℚ (flat U)) (s : e*e=1) :
    Nonempty (Sector U e ≃ Fin (2^m)) := by
  obtain ⟨t⟩ := count_of_split (projected_split s a)
  exact ⟨(Equiv.ofBijective _ (bijective s a)).trans t⟩

end SP03.Series.Small
end
