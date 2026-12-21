module
public import SP03.PolarScalar

/-! The coordinate length criterion with rigid directions allowed at infinity. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar
open Matrix Gauge.Plane.Pole
variable {m : ℕ} {U X V : Mat m F} {D W P Q : ComplexMat m} {q g : ℚ}

variable {S : Set (Entry m)}
def Test (S : Set (Entry m)) (D : ComplexMat m) :=
  ∀ W, central 0 W → Orth D W → Orth Dᵀ Wᵀ →
    (∀ i j, (i,j)∈S → W i j=0) → W≠0 → Full W ∧ W*Wᵀ=0 ∧ Rigid W

theorem sample_bounded (a : Gauge.Plane.Pole.Sample S D) (v : SimpleGram D) (t : Test S D) :
    EdIntegral D := by
  intro U X h b
  by_contra e
  obtain ⟨f⟩ := complex_model
  have y := (Series.transport f _ _).mp h
  have z : X≠0 := by rintro rfl; exact e (fun _ _ _ _ => rfl)
  obtain ⟨q,l,n⟩ := leading z
  have k : q<0 := lt_of_not_ge fun u => e (l.mono u)
  have c := transpose_branch h
  have r := orth_critical h b.1 l
  have p := orth_critical c b.1.tr l.tr
  rw [b.2] at r
  rw [part_transpose,part_transpose,b.2] at p
  have i : central 0 (part q X) := by
    refine ⟨infinity_critical h b.1 l k,?_⟩
    rw [transpose_zero,← part_transpose]
    exact infinity_critical c b.1.tr l.tr k
  have off (i j) (u : (i,j)∈S) : part q X i j=0 := by
    obtain ⟨δ,w⟩ := a.diff u
    have o := critical_perpendicular y l k.ne b.1 δ
    rwa [b.2,w,pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at o
  obtain ⟨f',z',a'⟩ := t _ i r p off n
  exact n (excluded v b.2 (of_critical h b.1) l rfl k f' z' a')

theorem length (a : Gauge.Plane.Pole.Sample S D) (v : SimpleGram D) (t : Test S D) :
    Module.Finite ℂ (PrimeFiber.AlgebraAt D) ∧
    Module.finrank ℂ (PrimeFiber.AlgebraAt D)=edDegree m := by
  have b : EdIntegral D := sample_bounded a v t
  have f := sample_finite a b
  exact ⟨finite_length f,finite_specialization f b⟩

theorem central_exclusion {d : Idx m → ℂ} (a : AlgebraicIndependent ℚ d)
    {f : F ≃+* ℂ} (h : central (f.mapMatrix U) (f.mapMatrix X))
    (b : over (diagonal d) U) (e : ¬low 0 X) :
    ∃ q, q<0 ∧ low q X ∧ Direction d (part q X) ∧ (part q X).rank ≤ (f.mapMatrix X).rank ∧
      ¬ (Full (part q X) ∧ part q X*(part q X)ᵀ=0 ∧ Rigid (part q X)) := by
  obtain ⟨q,k,l,w,r⟩ := Gauge.Plane.Pole.obstruction a h b e
  refine ⟨q,k,l,w,r,?_⟩
  rintro ⟨u,z,j⟩
  exact w.nz (excluded (diagonal_gram a) b.2 (of_central h b.1) l rfl k u z j)

end SP03.Series.Polar
end
