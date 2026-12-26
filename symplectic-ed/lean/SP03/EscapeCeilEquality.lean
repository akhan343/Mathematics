module
public import SP03.EscapeCeilHeight

/-! At the sharp local count the original labelled poles exhaust all
leading coefficients. The period must then be the leading denominator. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil.Grid
open Matrix Gauge.Plane.Pole DiagPhase DiagPhase.FlowPole DiagonalLoss
open SP03.Series.Jet.Combined
set_option maxHeartbeats 1800000
variable {d : I → ℂ} {V U : M} {q r : ℚ} {X : HF} {s k : ℕ}

def Covered (d : I → ℂ) (V : M) :=
  ∀ X : HF, critical (ray d V) X → Carry d base allOrders X →
    Good d V 1 1 X ∨ Good d V 3 1 X ∨ Good d V 2 1 X ∨ Good d V 4 3 X

def Expected (s k : ℕ) :=
  (s=1 ∧ k=1) ∨ (s=3 ∧ k=1) ∨ (s=2 ∧ k=1) ∨ (s=4 ∧ k=3)

theorem label_rate (x : Jobs) :
    pace x = pole 1 1 ∨ pace x = pole 3 1 ∨ pace x = pole 2 1 ∨ pace x = pole 4 3 := by
  rcases x with ((x|x)|⟨⟨o,e,t,i|⟨j|j,k⟩⟩|u,h⟩)|x <;>
    norm_num [pace,Jet.Mixed.rateAt,Jet.Half.rate,rate,rateL,pole,step]

theorem same_rate (l : low q X) (n : part q X ≠ 0)
    (t : low r X) (v : part r X ≠ 0) : q = r :=
  le_antisymm (le_of_not_gt fun g => v (low_iff.mp l _ g))
    (le_of_not_gt fun g => n (low_iff.mp t _ g))

theorem complete_labels (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (b : Labelled d V) (u : Nat.card (Local d V) ≤ 52) :
    ∃ g : Labels ≃ ConicPart d V allOrders,
      (∀ z, low (pace z.1) (g z).val.val.val ∧ part (pace z.1) (g z).val.val.val ≠ 0) ∧
      Function.Injective (fun z => (pace z.1,part (pace z.1) (g z).val.val.val)) := by
  obtain ⟨g,j,p,i⟩ := b
  let := esc_finite a h
  have e : Nat.card Labels = Nat.card (ConicPart d V allOrders) := by
    rw [labels_card,partition a h]
    change 416 = 8 * Nat.card (Local d V)
    have l := local_lower a h
    omega
  exact ⟨Equiv.ofBijective g ((Nat.bijective_iff_injective_and_card g).mpr ⟨j,e⟩),p,i⟩

theorem labelled_cover (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (b : Labelled d V) (u : Nat.card (Local d V) ≤ 52) : Covered d V := by
  obtain ⟨g,p,i⟩ := complete_labels a h b u
  intro X c w
  obtain ⟨q,_,t,l,n,o⟩ := w
  let x : Local d V := ⟨⟨⟨X,c⟩,fun v => n (low_iff.mp v _ t)⟩,q,trivial,t,l,n,o⟩
  let j : Local d V → Labels := fun y => g.symm ⟨y.val,base,y.property⟩
  have y (z : Local d V) : (g (j z)).val.val.val = z.val.val.val := by
    simp only [j,Equiv.apply_symm_apply]
  have v (z : Local d V) : low (pace (j z).1) z.val.val.val ∧
      part (pace (j z).1) z.val.val.val ≠ 0 := by
    simpa only [y] using p (j z)
  have r : pace (j x).1 = q := same_rate (v x).1 (v x).2 l n
  have per (s : ℕ) (m : phase ((s:ℚ)*q) = 1) : lattice s X := by
    let z := advance^[s] x
    have e : z.val.val.val = rot^[s] X := advance_iter x s
    have f : part q z.val.val.val = part q X := by rw [e,iter,m,one_smul]
    have l' : low q z.val.val.val := by
      apply low_iff.mpr
      intro r b
      rw [e,iter,low_iff.mp l _ b,smul_zero]
    have r' := same_rate (v z).1 (v z).2 l' (f.trans_ne n)
    have same : j z = j x := by
      apply i
      simp only [y,r,r',f]
      rfl
    apply (period_iff x s).mp
    have w : z.val.val.val = x.val.val.val := (y z).symm.trans (by rw [same,y])
    exact Subtype.ext (Subtype.ext (Subtype.ext w))
  have good (s k : ℕ) (j : 0<s) (e : q = pole s k) : Good d V s k X := by
    have m := phase_point j k 0
    rw [point,SP03.Series.Jet.FiniteCore.exponent,Nat.cast_zero,zero_sub] at m
    rw [Good,← e]
    exact ⟨c,l,n,o,per s (by rw [e]; exact m)⟩
  have z := label_rate (j x).1
  rw [r] at z
  rcases z with v|v|v|v
  · exact .inl (good _ _ (by decide) v)
  · exact .inr (.inl (good _ _ (by decide) v))
  · exact .inr (.inr (.inl (good _ _ (by decide) v)))
  exact .inr (.inr (.inr (good _ _ (by decide) v)))

theorem cover_transfer (h : FreeRay d V) (k : FreeRay d U) (b : Covered d U) :
    Covered d V := by
  obtain ⟨f,p⟩ := h.matching k
  let g : HF ≃+* HF := (extend_coeff f.toRingEquiv).mapMatrix
  have y : g (ray d V) = ray d U := by
    have t := FlowPole.map_ray (d:=d) f.toRingEquiv (fun i => on_constants f (.inl i)) V
    rw [p] at t
    exact t
  intro X c w
  have d' : critical (ray d U) (g X) := by
    rw [← y]
    exact (Series.transport (extend_coeff f.toRingEquiv) _ _).mp c
  have m (r : ℚ) : part r (g X) = f.toRingEquiv.mapMatrix (part r X) :=
    Matrix.ext fun _ _ => coeff_extend _ _ _
  have z (r : ℚ) : part r (g X) = 0 ↔ part r X = 0 := by
    rw [m,map_eq_zero_iff _ f.toRingEquiv.mapMatrix.injective]
  have e (r : ℚ) : low r (g X) ↔ low r X := by simp only [low_iff,z]
  obtain ⟨q,_,t,l,n,o⟩ := w
  have carry : Carry d base allOrders (g X) :=
    ⟨q,trivial,t,(e q).mpr l,(z q).not.mpr n,by rw [m]; exact base_map f o⟩
  have back (s j : ℕ) (v : Good d U s j (g X)) : Good d V s j X := by
    have l' := (e _).mp v.2.1
    have n' := (z _).not.mp v.2.2.1
    refine ⟨c,l',n',by rw [same_rate l' n' l n]; exact o,?_⟩
    intro i k r nz
    apply v.2.2.2.2 i k r
    have r' : ((g X) i k).coeff r = f ((X i k).coeff r) := coeff_extend _ _ _
    rw [r',map_ne_zero_iff _ f.injective]
    exact nz
  exact Or.imp (back 1 1) (Or.imp (back 3 1) (Or.imp (back 2 1) (back 4 3))) (b _ d' carry)

theorem covered_of_bound (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (u : Nat.card (Local d V) ≤ 52) : Covered d V := by
  obtain ⟨U,k,b⟩ := labelled_ray a
  exact cover_transfer h k (labelled_cover a k b ((between_rays h k base allOrders).trans_le u))

#print axioms covered_of_bound

end SP03.Series.EscapeCeil.Grid
end
