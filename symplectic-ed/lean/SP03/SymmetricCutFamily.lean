module
public import SP03.SymmetricCutProjective
public import SP03.OddDegree

/-! A ten-dimensional symmetric family. A projective exclusion on its tangent space transfers to independent parameters. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

abbrev I := Idx 4
abbrev Label := I ⊕ Bool
abbrev M := ComplexMat 4
abbrev Params := Label → ℂ
def slot (i j : I) : Option Label :=
  if i = j then some (.inl i)
  else if (i = vertex ∧ j = first) ∨ (j = vertex ∧ i = first) then some (.inr false)
  else if (i = vertex ∧ j = second) ∨ (j = vertex ∧ i = second) then some (.inr true)
  else none

def data {R : Type} [Zero R] (x : Label → R) : Mat 4 R :=
  of fun i j => (slot i j).elim 0 x

def base (d : I → ℂ) : Params := Sum.elim d (fun _ => 0)

theorem at_base (d : I → ℂ) : data (base d) = diagonal d := by
  ext i j
  by_cases e : i = j
  · subst j; simp [data,slot,base]
  simp only [data,slot,of_apply,diagonal_apply_ne _ e]
  simp [e,base]
  split_ifs <;> rfl

theorem transpose_data (x : Params) : (data x)ᵀ = data x := by
  have t : ∀ i j, slot j i = slot i j := by decide +kernel
  ext i j
  simp only [data,transpose_apply,of_apply,t i j]

theorem map_data {K L : Type} [CommRing K] [CommRing L] (g : K →+* L) (x : Label → K) :
    g.mapMatrix (data x) = data (g ∘ x) := by
  ext i j : 1
  change g ((slot i j).elim 0 x) = (slot i j).elim 0 (g ∘ x)
  cases slot i j
  · exact map_zero g
  · rfl

def Clear (D : M) :=
  ∀ Y, central 0 Y → Orth D Y → Orth Dᵀ Yᵀ → (∀ i, Y i i=0) → marks Y → Y=0

theorem transfer {U : Mat 4 F} {D : M} (b : over D U) (s : Clear D) (f : F ≃+* ℂ) :
    Clear (f.mapMatrix U) := by
  intro Y c h t z m
  let Z := f.symm.mapMatrix Y
  have k : f.mapMatrix Z=Y := Matrix.ext fun _ _ => f.apply_symm_apply _
  rw [← k] at h c t z m ⊢
  have g : central (f.mapMatrix (0 : Mat 4 F)) (f.mapMatrix Z) := by rw [map_zero]; exact c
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
  refine s _ ?_ right left ?_ ?_
  · have y (q : ℚ) : low q (0 : Mat 4 F) := fun _ _ _ _ => rfl
    have side_zero {X : Mat 4 F} (r : low q X)
        (a : Series.side (f.mapMatrix (0 : Mat 4 F)) (f.mapMatrix X)) :
        Series.side 0 (Series.part q X) := by
      obtain ⟨i,j⟩ := laws a
      have d := lead_bal j (((y q).sub r).tr.mul r)
      rw [part_mul ((y q).sub r).tr r,part_transpose,part_sub,part_zero] at d
      have o := congrArg (Series.part (q+q)) i
      rw [part_mul (r.tr.right jlow) r,right_part r.tr jlow,jpart,part_transpose,part_zero] at o
      rw [central_side_eq]
      exact ⟨o,(bal_skew _).mpr d⟩
    refine ⟨side_zero l g.1,?_⟩
    rw [transpose_zero,← part_transpose]
    apply side_zero l.tr
    rw [map_zero] at g ⊢
    have a := g.2
    rw [transpose_zero] at a
    exact a
  · intro i
    have e : Z i i=0 := f.injective ((z i).trans (map_zero f).symm)
    change (Z i i).coeff q=0
    rw [e]; rfl
  have r (i : I) (e : f (Z vertex i) + f (Z i vertex) = 0) :
      part q Z vertex i + part q Z i vertex = 0 := by
    have p : Z vertex i + Z i vertex=0 := f.injective (by rw [map_add,e,map_zero])
    exact congrArg (fun a : F => a.coeff q) p
  exact ⟨r _ m.1,r _ m.2⟩

def pos : Label → Entry 4 :=
  Sum.elim (fun i => (i,i)) (fun b => (vertex,if b then second else first))

theorem independent_clear {x : Params} (a : AlgebraicIndependent ℚ x) : Clear (data x) := by
  let B := Cut.liftZ Cut.witness ℂ
  obtain ⟨P,v,b⟩ := line_exists B
  obtain ⟨f⟩ := complex_model
  let L := formal P
  have k : over B L := v ▸ over_formal P
  let y := fun i => L (pos i).1 (pos i).2
  have r : over B (data y) := by
    constructor
    · intro i j q u
      change ((slot i j).elim 0 y).coeff q=0
      cases slot i j with
      | none => rfl
      | some l => exact k.1 (pos l).1 (pos l).2 q u
    ext i j : 1
    change ((slot i j).elim 0 y).coeff 0 = B i j
    have l (s : Label) : (y s).coeff 0 = B (pos s).1 (pos s).2 :=
      congrArg (fun M => M (pos s).1 (pos s).2) k.2
    rw [slot]
    split
    · subst j; exact l (.inl i)
    · rename_i ne
      have off (u v : I) (t : u ≠ v) : B u v=0 := by
        simp [B,Cut.liftZ,Cut.witness,diagonal_apply_ne _ t]
      rw [off i j ne]
      split
      · exact (l (.inr false)).trans (off vertex first (by decide))
      split
      · exact (l (.inr true)).trans (off vertex second (by decide))
      rfl
  have c := transfer r (fun _ => Cut.Verify.SymmetricMarks.clear) f
  have j : Function.Injective pos := by
    have p : ∀ i j, pos i = pos j → i = j := by decide +kernel
    exact fun i j => p i j
  have ai : AlgebraicIndependent ℚ (f ∘ y) := (independent_image f b).comp pos j
  obtain ⟨g,e⟩ := conjugate a ai
  have t : g.toRingHom.mapMatrix (data x) = f.toRingHom.mapMatrix (data y) := by
    rw [map_data,map_data]
    exact congrArg data (funext e)
  intro Y h u w z m
  apply g.mapMatrix.injective
  rw [map_zero]
  change Clear (f.toRingHom.mapMatrix (data y)) at c
  rw [← t] at c
  apply c _ _ ((orth_map g.toRingHom (data x) Y).mpr u)
    ((orth_map g.toRingHom (data x)ᵀ Yᵀ).mpr w)
    (fun i => (congrArg g (z i)).trans (map_zero g)) (marks_map g.toRingHom m)
  have h' := change_centre 0 Y (RingHom.id ℂ) g.toRingHom h
  rwa [map_zero] at h'

end SP03.SymmetricCut
end
