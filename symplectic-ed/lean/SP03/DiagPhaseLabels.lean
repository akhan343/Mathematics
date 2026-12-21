module
public import SP03.DiagPhaseValues

/-! Six ramified, eight ordinary stationary, and four trace points per conic. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

abbrev Label := (Fin 3 × Bool) ⊕ ((Bool ⊕ Unit) × Bool × Bool)
abbrev Triple := ℂ × ℂ × ℂ

def marked (i : Fin 3) (s : Bool) : Triple :=
  ![(0,1,phaseBit s),(1,0,phaseBit s),(1,phaseBit s,0)] i

def xyz (D : Data ℂ) : Label → Triple
  | .inl (i,s) => marked i s
  | .inr (j,s,t) => (1, choice (D.locus j) s, choice (-1-D.locus j) t)

variable {D : Data ℂ}
theorem conic (D : Data ℂ) (i : Label) :
    (xyz D i).1^2 + (xyz D i).2.1^2 + (xyz D i).2.2^2 = 0 := by
  rcases i with ⟨i,s⟩|⟨j,s,t⟩
  · fin_cases i <;> simp [xyz,marked,pow_two,sq_phase]
  simp only [xyz,choice_sq]
  ring

theorem normed (D : Data ℂ) (i : Label) :
    (xyz D i).1=1 ∨ (xyz D i).1=0 ∧ (xyz D i).2.1=1 := by
  rcases i with ⟨i,s⟩|⟨j,s,t⟩
  · fin_cases i <;> simp [xyz,marked]
  exact .inl rfl

theorem nonzero (D : Data ℂ) (i : Label) :
    (xyz D i).1≠0 ∨ (xyz D i).2.1≠0 ∨ (xyz D i).2.2≠0 := by
  rcases normed D i with h|⟨_,h⟩ <;> simp [h]

theorem different (h : good D ≠ 0) (i : Fin 3) (s : Bool) (j : Bool ⊕ Unit) (t u : Bool) :
    xyz D (.inl (i,s)) ≠ xyz D (.inr (j,t,u)) := by
  have a := (D.nonbranch h j)
  fin_cases i <;> simp [xyz,marked,Ne.symm (choice_nz a.1 t),Ne.symm (choice_nz a.2 u)]

theorem xyz_inj (h : good D ≠ 0) : Function.Injective (xyz D) := by
  rintro (⟨i,s⟩|⟨j,t,u⟩) (⟨k,r⟩|⟨l,v,w⟩) e
  · have nz (q : Bool) : phaseBit q ≠ 0 := by
      intro z
      have a := sq_phase q
      simp [z] at a
    fin_cases i <;> fin_cases k <;>
      simp [xyz,marked,nz,Ne.symm (nz _),phaseBit_inj.eq_iff] at e ⊢ <;> exact e
  · exact (different h i s l v w e).elim
  · exact (different h k r j t u e.symm).elim
  simp only [xyz,Prod.mk.injEq] at e
  have b := congrArg (fun x : ℂ => x^2) e.2.1
  simp only [choice_sq] at b
  obtain rfl := Data.locus_inj h b
  have a := D.nonbranch h j
  rw [choice_inj a.1 e.2.1,choice_inj a.2 e.2.2]

end SP03.Series.DiagPhase
end
