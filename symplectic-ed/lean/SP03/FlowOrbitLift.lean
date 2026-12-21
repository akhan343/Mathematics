module
public import SP03.FlowOrbitFamily0
public import SP03.FlowOrbitFamily1
public import SP03.FlowOrbitFamily2
public import SP03.FlowOrbitFamily3
public import SP03.FlowOrbitRoots
public import SP03.FourSplitFullCensus
public import SP03.PrimeGeometry

/-! Eight disjoint symmetric, mirror-fixed, free paired-sign orbits.
The roots used here come from the rank-four mirror packets over F₁₀₀₉.
The transversality check is in the full ambient space. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowOrbit
open Matrix PrimeLift PrimeFiber Matching
variable (K : Type) [Field K] [CharP K 1009] [IsAlgClosed K]

theorem realize (u : K) (h : (octic K).IsRoot u) : ∃ X : Mat 4 K, Seed X u := by
  obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (show 0<2 by decide)
  simp only [Polynomial.IsRoot.def,octic,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,one_mul,mul_eq_zero] at h
  rcases h with ((a|a)|a)|a
  · refine ⟨_,Family0.checked t ?_⟩
    norm_num [val]
    convert a using 1
    ring
  · refine ⟨_,Family1.checked t ?_⟩
    norm_num [val]
    convert a using 1
    ring
  · refine ⟨_,Family2.checked t ?_⟩
    norm_num [val]
    convert a using 1
    ring
  · refine ⟨_,Family3.checked t ?_⟩
    norm_num [val]
    convert a using 1
    ring

theorem residue :
    ∃ X : Fin 8 → Mat 4 K, Function.Injective (fun i => X i left left) ∧
      ∀ i, Seed (X i) (X i left left+20) := by
  obtain ⟨f,e,r⟩ := roots_eight K
  choose X u using fun i => realize K (f i) (r i)
  have a (i) : X i left left + 20 = f i := (u i).2.2.2.2
  refine ⟨X,fun i j t => e ?_,fun i => by rw [a]; exact u i⟩
  change X i left left = X j left left at t
  rw [← a,← a,t]

def GoodSeed (d : Ix → ℂ) (X : ComplexMat 4) :=
  Good d X ∧ Xᵀ = X ∧ mirror X = X ∧ ∀ j : Fin 3, X left (.inl j.succ) ≠ 0

theorem independent_eight :
    ∃ d : Ix → ℂ, AlgebraicIndependent ℚ d ∧ ∃ Z : Fin 8 → ComplexMat 4,
      Function.Injective (fun i => Z i left left) ∧ ∀ i, GoodSeed d (Z i) := by
  let : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  let := PrimeFiber.closed 1009
  let := PrimeFiber.characteristic 1009
  obtain ⟨P,b,s⟩ := residue (k 1009)
  obtain ⟨u,j,g,inj,a,r⟩ := lift_data (dataK (ZMod 1009))
  have eq : (red 1009).mapMatrix (diagonal u) = diagonal (dataK (k 1009)) := by
    rw [RingHom.mapMatrix_apply,diagonal_map (map_zero _),funext r]
    congr 1
    funext i
    exact map_natCast g (input i)
  have se (i) : Simple ((red 1009).mapMatrix (diagonal u)) (P i) := by
    rw [eq]; exact (s i).1
  choose X res using fun i => (full_lift (U:=diagonal u) (X:=P i) (se i)).exists
  let Z i := j.mapMatrix (X i)
  have trans (i) (l : Ix) : red 1009 (X i left l) = P i left l :=
    congrArg (fun A : Mat 4 (k 1009) => A left l) (res i).1
  refine ⟨_,a,Z,?_,fun i => ?_⟩
  · intro i l h
    have e : X i left left = X l left left := inj h
    apply b
    change P i left left = P l left left
    rw [← trans,← trans,e]
  have det : (jac ((red 1009).mapMatrix (diagonal u)) ((red 1009).mapMatrix (X i))).det ≠ 0 := by
    rw [(res i).1]; exact (se i).2
  have sj := map_simple j inj (U:=diagonal u) (X:=X i) ⟨(res i).2,nonzero_det _ det⟩
  have q : j.mapMatrix (diagonal u)=diagonal (j ∘ u) := diagonal_map (map_zero j)
  rw [q] at sj
  obtain ⟨t,m⟩ := sym_lift j inj (res i).2 det (by
    rw [(res i).1]; exact (s i).2.1) (by rw [(res i).1]; exact (s i).2.2.1)
  refine ⟨complex_point sj,t,m,fun l z => ?_⟩
  have e : X i left (.inl l.succ) = 0 := inj (z.trans (map_zero j).symm)
  exact (s i).2.2.2.1 l (by rw [← trans,e,map_zero])

variable {d : Ix → ℂ}
theorem complex_eight (v : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin 8 → ComplexMat 4, Function.Injective (fun i => Z i left left) ∧
      ∀ i, GoodSeed d (Z i) := by
  obtain ⟨u,a,X,l,h⟩ := independent_eight
  obtain ⟨f,e⟩ := Series.conjugate a v
  refine ⟨fun i => (X i).map f,f.injective.comp l,fun i =>
    ⟨Matching.transfer f e (h i).1,?_,?_,?_⟩⟩
  · exact congrArg f.toRingHom.mapMatrix (h i).2.1
  · change mirror (f.toRingHom.mapMatrix (X i)) = f.toRingHom.mapMatrix (X i)
    rw [← mirror_map,(h i).2.2.1]
  · intro j
    exact (map_ne_zero_iff f f.injective).mpr ((h i).2.2.2 j)

theorem support_free {X : ComplexMat 4} (h : ∀ j : Fin 3, X left (.inl j.succ) ≠ 0) :
    loose X := by
  intro g eq
  have q := (agrees (d:=fun _ => 0) g X).mp eq
  have e : ∀ g : Masks, (∀ j : Fin 3, bits g 0 = bits g j.succ) → g = 0 := by decide +kernel
  exact e g (fun j => by
    by_contra t
    exact h j (q left (.inl j.succ) t))

theorem eight (v : AlgebraicIndependent ℚ d) : 8 ≤ Census32.U d := by
  obtain ⟨X,b,h⟩ := complex_eight v
  let a (i) : SymReg d := ⟨⟨⟨X i,(h i).1⟩,support_free (h i).2.2.2⟩,(h i).2.1⟩
  let t (i) : (symExtra d).Tagged 0 := ⟨a i,by
    rw [zero_vadd]
    exact Subtype.ext (Subtype.ext (Subtype.ext (h i).2.2.1))⟩
  let f (i) : (symExtra d).Labels 0 := Quotient.mk _ (t i)
  have hi : Function.Injective f := by
    intro i j k
    obtain ⟨g,p⟩ := Quotient.exact k
    apply b
    have z := congrArg (fun y : (symExtra d).Tagged 0 => y.val.val.val.val left left) p
    change spin g (X j) left left = X i left left at z
    rw [spin_entry,mul_right_comm,show sg g left*sg g left=1 from Census.sign_square _,one_mul] at z
    exact z.symm
  simpa only [Census32.U,Nat.card_fin] using Nat.card_le_card_of_injective _ hi

#print axioms eight
end SP03.Triple.FourSplit.FlowOrbit

