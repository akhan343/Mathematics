module
public import SP03.EscapeCeilTransfer
public import SP03.JetCount

/-! Isolating the known conic contributions. The projective condition
is not needed to bound the number of further poles on these conics. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil
open Matrix Gauge.Plane.Pole DiagPhase DiagPhase.FlowPole DiagonalLoss AlgBridge
open SP03.Series.Jet SP03.Series.Jet.Combined
set_option maxHeartbeats 2400000

variable {d : I → ℂ} {V : M} {u : Fin 8 → ℂ} {v : Fin 4 → ℂ}

private theorem shape_projective (d : I → ℂ) (o e t : Bool) (z : ℂ) :
    Shape d (o,e,t) (projective d o (phaseBit e) (signBit t) z) :=
  ⟨1-z^2,Complex.I*(1+z^2),2*z,rfl⟩

theorem shape_of_job (d : I → ℂ) (V : M) (u : Fin 8 → ℂ) (v : Fin 4 → ℂ)
    (x : Jobs) : ∃ p, Shape d p (Combined.dir d V u v x) := by
  have b (j : Choices) : ∃ p, Shape d p (BoundaryRoute.candidate d V j) :=
    ⟨_,shape_projective _ _ _ _ _⟩
  rcases x with ((⟨o,e,t,i⟩|j)|⟨⟨o,e,t,i⟩|j,h⟩)|⟨o,e,t,i⟩
  · exact ⟨_,shape_projective d o e t (u i)⟩
  · exact b j
  · exact ⟨(o,e,t),(xyz (data d) i).1,(xyz (data d) i).2.1,(xyz (data d) i).2.2,rfl⟩
  · exact b (numbering j)
  exact ⟨_,shape_projective d o e t (v i)⟩

def allOrders (_ : ℚ) := True
abbrev Local (d : I → ℂ) (V : M) := Group d V base allOrders

abbrev Labels := Σ x : Jobs, Fin (mult x)

theorem labels_card : Nat.card Labels = 416 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,
    show (fun x : Jobs => Fintype.card (Fin (mult x))) = mult by funext x; simp,Combined.size]

def Labelled (d : I → ℂ) (V : M) :=
  ∃ g : Labels → ConicPart d V allOrders, Function.Injective g ∧
    (∀ z, low (pace z.1) (g z).val.val.val ∧ part (pace z.1) (g z).val.val.val ≠ 0) ∧
    Function.Injective (fun z => (pace z.1,part (pace z.1) (g z).val.val.val))

/-- A disjoint list of 416 labelled poles, each on the conics. -/
theorem conic_list (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (i : Function.Injective u) (j : Function.Injective v)
    (l : ∀ x, Hit (ray d V) (-1/2) (Half.lineAt d u x))
    (m : ∀ x, Hit (ray d V) (-3/4) (Half.lineAt d v x)) :
    Labelled d V := by
  have b : ∀ k ∈ Jet.Mixed.marks, Example d k := by
    intro k hk
    simp only [Jet.Mixed.marks,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> exact JetMark.marked_pole a _
  have k (x : Jobs) : Hit (ray d V) (pace x) (Combined.dir d V u v x) := by
    rcases x with ((x|x)|x)|x
    · exact l x
    · exact all_sixteen a h x
    · exact hit_of_example a h x.val (b _ x.property)
    exact m x
  have t (x : Jobs) : Combined.dir d V u v x ≠ 0 := by
    rcases x with (x|x)|x
    · exact Half.nonzero a V u x
    · exact direction_ne a V x.val
    exact Half.nonzero a V v (.inl x)
  choose X c y n w using fun x => (k x).represent (t x)
  obtain ⟨g,inj,e⟩ := spin_injection mult pace (fun x => (rate_mult x).1)
    (fun x => (rate_mult x).2) X c y n (fun x z p r =>
      Combined.unique a h i j x z p ((w x).symm.trans (r.trans (w z))))
  have mem (z : Σ x, Fin (mult x)) : ∃ p, Carry d p allOrders (g z).val.val := by
    obtain ⟨x,z⟩ := z
    obtain ⟨p,r⟩ := shape_of_job d V u v x
    rw [e]
    refine ⟨p,pace x,trivial,(rate_mult x).1,low_iff.mpr ?_,?_,?_⟩
    · intro q hq
      rw [iter,low_iff.mp (y x) _ hq,smul_zero]
    · rw [iter]
      exact smul_ne_zero (Complex.exp_ne_zero _) (n x)
    obtain ⟨s,j⟩ := Submodule.span_singleton_eq_span_singleton.mp (w x).symm
    rw [iter,← j]
    exact (r.scale (s:ℂ)).scale _
  refine ⟨fun x => ⟨g x,mem x⟩,fun _ _ k => inj (congrArg Subtype.val k),?_,?_⟩
  · rintro ⟨x,r⟩
    change low (pace x) (g ⟨x,r⟩).val.val ∧ part (pace x) (g ⟨x,r⟩).val.val ≠ 0
    rw [e,iter]
    refine ⟨low_iff.mpr ?_,smul_ne_zero (Complex.exp_ne_zero _) (n x)⟩
    intro q hq
    rw [iter,low_iff.mp (y x) _ hq,smul_zero]
  rintro ⟨x,r⟩ ⟨z,s⟩ b
  have p : pace x = pace z := congrArg Prod.fst b
  have l : part (pace x) (g ⟨x,r⟩).val.val = part (pace z) (g ⟨z,s⟩).val.val :=
    congrArg Prod.snd b
  rw [e,e,iter,iter] at l
  have same (x : Jobs) (r : Fin (mult x)) :
      line (part (pace x) (X x)) =
      line (phase ((r.val:ℚ)*pace x) • part (pace x) (X x)) :=
    Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 _ (Complex.exp_ne_zero _),rfl⟩
  have xz := Combined.unique a h i j x z p
    (by rw [← w,← w,same x r,same z s,l])
  subst z
  have rs := (rate_mult x).2 ((smul_left_injective ℂ (n x)) l)
  rw [rs]

theorem labelled_ray (a : AlgebraicIndependent ℚ d) :
    ∃ U, FreeRay d U ∧ Labelled d U := by
  obtain ⟨u,i,l⟩ := JetSpot.eight a
  obtain ⟨v,j,m⟩ := JetSpot.Trace.four a
  let W : Half.Index 8 ⊕ Half.Index 4 → ComplexMat 4 :=
    Sum.elim (Half.lineAt d u) (Half.lineAt d v)
  have nz (x) : W x ≠ 0 := by
    rcases x with x|x
    · exact Half.nonzero a 0 u (.inl x)
    exact Half.nonzero a 0 v (.inl x)
  obtain ⟨U,k,n⟩ := free_avoid d W nz
  have l' : ∀ x, Hit (ray d U) (-1/2) (Half.lineAt d u x) :=
    Half.transported a k (fun o e t r => n (.inl (o,e,t,r))) fun r _ b y => (l r).hit a b y
  have m' : ∀ x, Hit (ray d U) (-3/4) (Half.lineAt d v x) :=
    Combined.transported a k (fun o e t r => n (.inr (o,e,t,r))) fun r _ b y => (m r).hit a b y
  exact ⟨U,k,conic_list a k i j l' m'⟩

theorem local_lower (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    52 ≤ Nat.card (Local d V) := by
  obtain ⟨U,k,g,j,_⟩ := labelled_ray a
  let := esc_finite a k
  have w := Nat.card_le_card_of_injective g j
  rw [labels_card] at w
  rw [partition a k,← between_rays k h base] at w
  change 416 ≤ 8 * Nat.card (Local d V) at w
  omega

abbrev Outside (d : I → ℂ) (V : M) :=
  {x : Esc (ray d V) // ¬∃ p, Carry d p allOrders x.val.val}

theorem split (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    Nat.card (Esc (ray d V)) = 8 * Nat.card (Local d V) + Nat.card (Outside d V) := by
  classical
  let := esc_finite a h
  have r := Nat.card_congr (Equiv.sumCompl
    (fun x : Esc (ray d V) => ∃ p, Carry d p allOrders x.val.val))
  rw [Nat.card_sum] at r
  exact r.symm.trans (congrArg (· + Nat.card (Outside d V)) (partition a h allOrders))

theorem degree_estimate (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    31392 + 8 * (Nat.card (Local d V) - 52) + Nat.card (Outside d V) ≤ edDegree 4 := by
  obtain ⟨g⟩ := complex_model
  have k := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h.joint a)
  have w := (regular_add_poles (input_reduction d (mono_low 1 V) one_pos) k).2
  change Nat.card (Triple.FourSplit.Reg d) + Nat.card (Esc (ray d V)) ≤ edDegree 4 at w
  rw [split a h] at w
  have m := PolynomialArc.regular_bound a
  have l := local_lower a h
  omega

theorem local_gap (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    Nat.card (Local d V) = 52 ∨ 31400 ≤ edDegree 4 := by
  have w := degree_estimate a h
  have l := local_lower a h
  omega

#print axioms local_lower
#print axioms split
#print axioms degree_estimate
#print axioms local_gap

end SP03.Series.EscapeCeil
end
