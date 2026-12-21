module
public import SP03.DiagPhaseTrace

/-! Completeness on the normalized conic for the stationary and trace equations. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

variable {D : Data ℂ}

def selected (D : Data ℂ) (p : Triple) : Prop :=
  let x := p.1
  let y := p.2.1
  let z := p.2.2
  (x=1 ∨ x=0 ∧ y=1) ∧ x^2+y^2+z^2=0 ∧
   (x=0 ∨ y=0 ∨ z=0 ∨ D.p (y^2)=0 ∨ D.m.1+y^2*D.m.2=0)

theorem value_iff (g : good D ≠ 0) (u : ℂ) :
    D.p u=0 ∨ D.m.1+u*D.m.2=0 ↔ ∃ i, D.locus i = u := by
  constructor
  · rintro (e|e)
    · obtain ⟨k,rfl⟩ := (Data.roots g u).mp e
      exact ⟨.inl k,rfl⟩
    have n := (Data.clear (Data.check g).2.2.2.2.2.2).2.1
    refine ⟨.inr (),mul_right_cancel₀ n ?_⟩
    change D.exceptional * D.m.2 = u * D.m.2
    linear_combination Data.trace_zero g - e
  rintro ⟨i|i,rfl⟩
  · exact Or.inl (Data.at_root g i)
  exact Or.inr (Data.trace_zero g)

theorem choice_all {u y : ℂ} (s : y^2=u) : ∃ b, choice u b=y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (s.trans (sqC u).symm) with h|h
  · exact ⟨true,by simp [choice,signBit,h]⟩
  exact ⟨false,by simp [choice,signBit,h]⟩

theorem exhaust (g : good D ≠ 0) : {p | selected D p}=Set.range (xyz D) := by
  ext p
  constructor
  · rcases p with ⟨x,y,z⟩
    rintro ⟨xn,t,e⟩
    change x^2+y^2+z^2=0 at t
    rcases xn with h|⟨h,j⟩
    · change x=1 at h
      subst x
      change (1:ℂ)=0 ∨ y=0 ∨ z=0 ∨ _ at e
      rcases e with k|k|k|k
      · exact (one_ne_zero k).elim
      · subst y
        obtain ⟨b,rfl⟩ := AlgBridge.phase_exists (e:=z) (by linear_combination t)
        exact ⟨.inl (1,b),rfl⟩
      · subst z
        obtain ⟨b,rfl⟩ := AlgBridge.phase_exists (e:=y) (by linear_combination t)
        exact ⟨.inl (2,b),rfl⟩
      obtain ⟨i,s⟩ := (value_iff g (y^2)).mp k
      obtain ⟨b,m⟩ := choice_all s.symm
      obtain ⟨c,n⟩ := choice_all (show z^2 = -1-D.locus i from by rw [s]; linear_combination t)
      exact ⟨.inr (i,b,c),by simp only [xyz,m,n]⟩
    change x=0 at h
    change y=1 at j
    subst x y
    obtain ⟨b,rfl⟩ := AlgBridge.phase_exists (e:=z) (by linear_combination t)
    exact ⟨.inl (0,b),rfl⟩
  rintro ⟨i,rfl⟩
  refine ⟨normed D i,conic D i,?_⟩
  rcases i with ⟨i,b⟩|⟨k,b,c⟩
  · fin_cases i <;> simp [xyz,marked]
  right; right; right
  simp only [xyz,choice_sq]
  exact (value_iff g _).mpr ⟨k,rfl⟩

theorem eighteen (g : good D ≠ 0) : {p | selected D p}.ncard=18 := by
  rw [exhaust g,Set.ncard_range_of_injective (xyz_inj g)]
  simp [Label]

end SP03.Series.DiagPhase
end
