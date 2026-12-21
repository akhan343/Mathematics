module
public import SP03.FlowOrbitLift
public import SP03.FlowOrbitWRoots

/-! Twenty mirror-fixed orbits with trivial stabilizer under paired signs and transpose. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowOrbit.Asymmetric
open Matrix PrimeLift PrimeFiber Matching
variable (K : Type) [Field K] [CharP K 1009] [IsAlgClosed K]
def Supplies (K : Type) [Field K] :=
  ∃ X : Fin 20 → Mat 4 K, Function.Injective (fun i => X i left left) ∧
      ∀ i, Seed (X i) (X i left left+2)

def GoodSeed (d : Ix → ℂ) (X : ComplexMat 4) :=
  Good d X ∧ mirror X = X ∧ (∀ j : Fin 3, X left (.inl j.succ) ≠ 0) ∧
    X left nextIx ≠ X nextIx left ∧ X left nextIx ≠ -X nextIx left

theorem independent_twenty (res : ∀ K : Type, [Field K] → [CharP K 1009] →
    [IsAlgClosed K] → Supplies K) :
    ∃ d : Ix → ℂ, AlgebraicIndependent ℚ d ∧ ∃ Z : Fin 20 → ComplexMat 4,
      Function.Injective (fun i => Z i left left) ∧ ∀ i, GoodSeed d (Z i) := by
  let : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  let := PrimeFiber.closed 1009
  let := PrimeFiber.characteristic 1009
  obtain ⟨P,b,s⟩ := res (k 1009)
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
  have m : mirror (Z i) = Z i := by
    have e := PrimeFiber.unique (res i).2 (mirror_eqs u (res i).2)
      (by rw [mirror_map,(res i).1,(s i).2.1]) det
    change mirror (j.mapMatrix (X i)) = _
    rw [← mirror_map,e]
  refine ⟨complex_point sj,m,?_,?_,?_⟩
  · intro l z
    have e : X i left (.inl l.succ) = 0 := inj (z.trans (map_zero j).symm)
    exact (s i).2.2.1 l (by rw [← trans,e,map_zero])
  · intro z
    have e : X i left nextIx = X i nextIx left := inj z
    apply (s i).2.2.2.1
    rw [← (res i).1]
    exact congrArg (red 1009) e
  · intro z
    have e : X i left nextIx = -X i nextIx left := inj (z.trans (map_neg j _).symm)
    apply (s i).2.2.2.2.1
    rw [← (res i).1]
    exact (congrArg (red 1009) e).trans (map_neg _ _)

variable {d : Ix → ℂ}
theorem complex_twenty (res : ∀ K : Type, [Field K] → [CharP K 1009] →
    [IsAlgClosed K] → Supplies K) (v : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin 20 → ComplexMat 4, Function.Injective (fun i => Z i left left) ∧
      ∀ i, GoodSeed d (Z i) := by
  obtain ⟨u,a,X,l,h⟩ := independent_twenty res
  obtain ⟨f,e⟩ := Series.conjugate a v
  refine ⟨fun i => (X i).map f,f.injective.comp l,fun i =>
    ⟨Matching.transfer f e (h i).1,?_,?_,?_,?_⟩⟩
  · change mirror (f.toRingHom.mapMatrix (X i)) = f.toRingHom.mapMatrix (X i)
    rw [← mirror_map,(h i).2.1]
  · intro j
    exact (map_ne_zero_iff f f.injective).mpr ((h i).2.2.1 j)
  · exact f.injective.ne (h i).2.2.2.1
  · intro k
    exact (h i).2.2.2.2 (f.injective (k.trans (map_neg f _).symm))

theorem no_twist {X : ComplexMat 4} (p : GoodSeed d X) : ¬ untwisted X := by
  rintro ⟨g,q⟩
  have e := congrArg (fun Y : ComplexMat 4 => Y left nextIx) q
  change spin g Xᵀ left nextIx = X left nextIx at e
  have k : sg g left = 1 := by simp [sg,left,Pencil.halfIdx,bits,Census.sign]
  rw [spin_entry,k,one_mul,transpose_apply,sg,Census.sign] at e
  split at e
  · rw [mul_one] at e; exact p.2.2.2.1 e.symm
  · rw [mul_neg_one] at e; exact p.2.2.2.2 e.symm

theorem count (res : ∀ K : Type, [Field K] → [CharP K 1009] →
    [IsAlgClosed K] → Supplies K) (v : AlgebraicIndependent ℚ d) : 20 ≤ Census32.W d := by
  obtain ⟨X,b,h⟩ := complex_twenty res v
  let a (i) : Rest d := ⟨⟨⟨X i,(h i).1⟩,support_free (h i).2.2.1⟩,no_twist (h i)⟩
  let t (i) : (restExtra d).Tagged 0 := ⟨a i,by
    rw [zero_vadd]
    exact Subtype.ext (Subtype.ext (Subtype.ext (h i).2.1))⟩
  let f (i) : (restExtra d).Labels 0 := Quotient.mk _ (t i)
  have hi : Function.Injective f := by
    intro i j k
    obtain ⟨g,p⟩ := Quotient.exact k
    apply b
    have z := congrArg (fun y : (restExtra d).Tagged 0 => y.val.val.val.val left left) p
    change bigAct g (X j) left left = X i left left at z
    unfold bigAct at z
    split at z <;>
      rw [spin_entry,mul_right_comm,show sg g.1 left*sg g.1 left=1 from Census.sign_square _,one_mul] at z <;>
      exact z.symm
  simpa only [Census32.W,Nat.card_fin] using Nat.card_le_card_of_injective _ hi
end SP03.Triple.FourSplit.FlowOrbit.Asymmetric

