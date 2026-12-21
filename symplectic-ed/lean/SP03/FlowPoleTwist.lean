module
public import SP03.FlowPoleChart

/-! Twisting the input backwards constructs conjugate leading coefficients
even when the perturbation itself is not twist invariant. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss Function
set_option maxHeartbeats 2400000
variable {U V X Y : HF} {d : I → ℂ} {E L : M} {q : ℚ}

theorem jet_back (h : Jet (rot U) (diagonal d) E) :
    Jet U (diagonal d) E := by
  have e : Jet (rot U) (diagonal d) E ↔ low 2 (rot (U-ray d E)) := by
    rw [rot,rot,map_sub,twist_ray]
    rfl
  have a := e.mp h
  apply low_iff.mpr
  intro q l
  exact (smul_eq_zero.mp ((iter (U-ray d E) 1 q).symm.trans (low_iff.mp a q l))).resolve_left
    (Complex.exp_ne_zero _)

theorem preimage (h : Jet U (diagonal d) E) (n : ℕ) :
    ∃ V, Jet V (diagonal d) E ∧ rot^[n] V=U := by
  induction n with
  | zero => exact ⟨U,h,rfl⟩
  | succ n ih =>
    obtain ⟨V,v,k⟩ := ih
    obtain ⟨W,w⟩ := (turn.mapMatrix : HF ≃+* HF).surjective V
    change rot W = V at w
    refine ⟨W,jet_back (by rwa [w]),?_⟩
    rw [iterate_succ_apply,w,k]

theorem turn_solution (c : critical V X) (n : ℕ) :
    critical (rot^[n] V) (rot^[n] X) := by
  induction n with
  | zero => exact c
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact (transport turn _ _).mp ih

/-- A single leading coefficient on each preimage suffices. -/
theorem seed_twist (h : Jet U (diagonal d) E)
    (seed : ∀ V, Jet V (diagonal d) E →
      ∃ X : HF, critical V X ∧ low q X ∧ part q X=L) (n : ℕ) :
    ∃ Y : HF, critical U Y ∧ low q Y ∧ part q Y=phase ((n:ℚ)*q) • L := by
  obtain ⟨V,j,e⟩ := preimage h n
  obtain ⟨X,c,l,k⟩ := seed V j
  refine ⟨rot^[n] X,e ▸ turn_solution c n,low_iff.mpr (fun r b => ?_),?_⟩
  · rw [iter,low_iff.mp l r b,smul_zero]
  rw [iter,k]

def depthL : Label → ℕ
  | .inl _ => 4
  | .inr (.inl _,_) => 6
  | .inr (.inr _,_) => 9

def depth : Slot → ℕ := Sum.elim (fun i => depthL i.2.2.2) (fun _ => 12)

theorem rate_eq (i : Slot) : -(depth i : ℚ)/12=rate i := by
  rcases i with ⟨_,_,_,x|⟨y|y,z⟩⟩|i <;> norm_num [rate,rateL,depth,depthL]

/-- All data are over the complex numbers and polynomial rings. -/
structure Family (d : I → ℂ) (E : M) where
  L : Slot → M
  nonzero : ∀ i, L i ≠ 0
  fixed : ∀ i, AlgBridge.line (L (.inl i)) = AlgBridge.line (lead d i)
  moving : Injective (fun j => AlgBridge.line (L (.inr j)))
  certificates : ∀ i, ∃ c : Chart, c.Valid (diagonal d) E (L i) (depth i)

theorem Family.seed (f : Family d E) (i : Slot) (V : HF) (h : Jet V (diagonal d) E) :
    ∃ X : HF, critical V X ∧ low (rate i) X ∧ part (rate i) X=f.L i := by
  obtain ⟨c,t⟩ := f.certificates i
  rw [← rate_eq i]
  exact Chart.seed t h

theorem Family.ray_witnesses (f : Family d E) : Witnesses d E := by
  have h : Jet (ray d E) (diagonal d) E := Jet.linear _ _
  choose X c l y using fun i => f.seed i _ h
  have r (i : Slot) : initial X i = AlgBridge.line (f.L i) := by rw [initial,y]
  exact ⟨X,c,l,fun i => by rw [y]; exact f.nonzero i,fun i => (r _).trans (f.fixed i),
    fun i j e => f.moving ((r _).symm.trans (e.trans (r _)))⟩

theorem Family.lines (f : Family d E) (a : AlgebraicIndependent ℚ d) (i j : Slot)
    (p : rate i = rate j) (k : AlgBridge.line (f.L i) = AlgBridge.line (f.L j)) :
    i=j := by
  have ne (i : Index) (j : Fin 16) : rate (.inl i) ≠ rate (.inr j) := by
    rcases i with ⟨_,_,_,x|⟨b|b,h⟩⟩ <;> norm_num [rate,rateL]
  rcases i with i|i <;> rcases j with j|j
  · rw [f.fixed,f.fixed] at k
    exact congrArg Sum.inl (separate a k)
  · exact (ne i j p).elim
  · exact (ne j i p.symm).elim
  exact congrArg Sum.inr (f.moving k)

end SP03.Series.DiagPhase.FlowPole
end
