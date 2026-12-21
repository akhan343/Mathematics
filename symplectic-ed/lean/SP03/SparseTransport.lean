module
public import SP03.SparseDirection

/-! Transporting the absence of a projective direction from one member of a coordinate family to every independent member. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {D Y : ComplexMat m} {S : Set (Entry m)} {d : Idx m → ℂ}


theorem initial_clear (b : over D U) (s : ClearAt S D) (f : F ≃+* ℂ) :
    ClearAt S (f.mapMatrix U) := by
  intro Y c h t z
  let Z := f.symm.mapMatrix Y
  have k : f.mapMatrix Z=Y := Matrix.ext fun _ _ => f.apply_symm_apply _
  rw [← k] at h c t z ⊢
  have g : central (f.mapMatrix (0 : Mat m F)) (f.mapMatrix Z) := by rw [map_zero]; exact c
  have u := (orth_map f.toRingHom U Z).mp h
  have v := (orth_map f.toRingHom Uᵀ Zᵀ).mp t
  suffices Z=0 by rw [this,map_zero]
  by_contra n
  obtain ⟨q,l,w⟩ := leading n
  have left := orth_initial v b.1.tr l.tr
  have right := orth_initial u b.1 l
  rw [part_transpose,part_transpose,b.2] at left
  rw [b.2] at right
  apply w
  apply s _ _ right left
  · intro i j a
    have zero : Z i j=0 := f.injective ((z i j a).trans (map_zero f).symm)
    change (Z i j).coeff q=0
    rw [zero]; rfl
  have y (q : ℚ) : low q (0 : Mat m F) := fun _ _ _ _ => rfl
  have side_zero {X : Mat m F} (r : low q X)
      (h : SP03.Series.side (f.mapMatrix (0 : Mat m F)) (f.mapMatrix X)) :
      SP03.Series.side 0 (Series.part q X) := by
    obtain ⟨i,a⟩ := laws h
    have d := lead_bal a (((y q).sub r).tr.mul r)
    rw [part_mul ((y q).sub r).tr r,part_transpose,part_sub,part_zero] at d
    have o := congrArg (Series.part (q+q)) i
    rw [part_mul (r.tr.right jlow) r,right_part r.tr jlow,jpart,part_transpose,part_zero] at o
    rw [central_side_eq]
    exact ⟨o,(bal_skew _).mpr d⟩
  refine ⟨side_zero l g.1,?_⟩
  rw [transpose_zero,← part_transpose]
  apply side_zero l.tr
  rw [map_zero]
  rw [map_zero] at g
  have v := g.2
  rw [transpose_zero] at v
  exact v

theorem sample_agree {A B : ComplexMat m} (a : Sample S A) (b : Sample S B) :
    ∃ g : ℂ ≃+* ℂ, g.mapMatrix A=B := by
  obtain ⟨g,v⟩ := conjugate a.independent b.independent
  refine ⟨g,Matrix.ext fun i j => ?_⟩
  by_cases h : (i,j)∈S
  · exact v ⟨_,h⟩
  change g (A i j)=_
  rw [a.off i j h,map_zero,b.off i j h]

theorem transport_clear {A B : ComplexMat m} (a : Sample S A) (b : Sample S B)
    (s : ClearAt S B) : ClearAt S A := by
  obtain ⟨g,rfl⟩ := sample_agree a b
  intro Y c u v h
  have z : central 0 (g.mapMatrix Y) := by
    have t := change_centre 0 Y (RingHom.id ℂ) g.toRingHom c
    rw [map_zero] at t
    exact t
  have k := s _ z ((orth_map g.toRingHom A Y).mpr u)
    ((orth_map g.toRingHom Aᵀ Yᵀ).mpr v)
    (by intro i j p; change g (Y i j)=0; rw [h i j p,map_zero])
  apply g.mapMatrix.injective
  rw [k,map_zero]

theorem sample_clear (a : Sample S D) {B : ComplexMat m} (s : ClearAt S B)
    (h : ∀ i j, (i,j)∉S → B i j=0) : ClearAt S D := by
  classical
  obtain ⟨P,v,b⟩ := line_exists B
  obtain ⟨f⟩ := complex_model
  let L := formal P
  have k : over B L := v ▸ over_formal P
  let T : Mat m F := of fun i j => if (i,j)∈S then L i j else 0
  have u : over B T := by
    constructor
    · intro i j q t
      by_cases y : (i,j)∈S
      · simpa [T,y] using k.1 i j q t
      simp [T,y]
    ext i j : 1
    by_cases y : (i,j)∈S
    · simpa [T,Series.part,y] using congrArg (fun M => M i j) k.2
    simp [T,y,Series.part,h _ _ y]
  apply transport_clear a _ (initial_clear u s f)
  constructor
  · intro i j t
    change f (T i j)=0
    simp [T,t]
  have q := (independent_image f b).comp (fun i : S => i.val) Subtype.val_injective
  have r : (fun i : S => flat (f.mapMatrix T) i.val) =
      (flat (image f P) ∘ (fun i : S => i.val)) := by
    funext i
    change f (T i.val.1 i.val.2)=f (L i.val.1 i.val.2)
    rw [show T i.val.1 i.val.2= _ from ite_eq_left i.property]
  rwa [r]

end Pole

end SP03.Series.Gauge.Plane
end

