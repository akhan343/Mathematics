module
public import SP03.FlowOrbitLift
public import SP03.FlowOrbitVRoots

/-! Twenty-seven symmetric orbits with trivial stabilizer under paired signs and mirror. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowOrbit.Symmetric
open Matrix PrimeLift PrimeFiber Matching
variable (K : Type) [Field K] [CharP K 1009] [IsAlgClosed K]
def Supplies (K : Type) [Field K] :=
  ∃ X : Fin 27 → Mat 4 K, Function.Injective (fun i => X i left left) ∧
      ∀ i, Seed (X i) (X i left left+8)

def GoodSeed (d : Ix → ℂ) (X : ComplexMat 4) :=
  Good d X ∧ Xᵀ = X ∧ (∀ j : Fin 3, X left (.inl j.succ) ≠ 0) ∧ X left nextIx ≠ 0

theorem transpose_lift {p : ℕ} [Fact p.Prime] {d : Ix → O p} (j : O p →+* ℂ)
    (inj : Function.Injective j) {X : Mat 4 (O p)} (e : eqs (diagonal d) X=0)
    (s : (jac ((red p).mapMatrix (diagonal d)) ((red p).mapMatrix X)).det ≠ 0)
    (a : ((red p).mapMatrix X)ᵀ = (red p).mapMatrix X) :
    (j.mapMatrix X)ᵀ = j.mapMatrix X := by
  have k : eqs (j.mapMatrix (diagonal d)) (j.mapMatrix X)=0 := by rw [← eqs_map,e,map_zero]
  have c : critical (j.mapMatrix (diagonal d)) (j.mapMatrix X) :=
    (full_zero (flat (j.mapMatrix (diagonal d))) (flat (j.mapMatrix X))).mp (congrArg flat k)
  have y := Series.transpose_branch c
  have v : (j.mapMatrix (diagonal d))ᵀ=j.mapMatrix (diagonal d) := by
    change j.mapMatrix (diagonal d)ᵀ = _
    rw [diagonal_transpose]
  rw [v] at y
  have t : eqs (diagonal d) Xᵀ=0 := by
    apply Matrix.map_injective inj
    change j.mapMatrix (eqs (diagonal d) Xᵀ) = j.mapMatrix 0
    rw [eqs_map,map_zero]
    exact congrArg matrixOf ((full_zero (flat (j.mapMatrix (diagonal d))) (flat (j.mapMatrix Xᵀ))).mpr y)
  have k₁ := PrimeFiber.unique e t a s
  exact congrArg j.mapMatrix k₁

theorem independent_twenty_seven (res : ∀ K : Type, [Field K] → [CharP K 1009] →
    [IsAlgClosed K] → Supplies K) :
    ∃ d : Ix → ℂ, AlgebraicIndependent ℚ d ∧ ∃ Z : Fin 27 → ComplexMat 4,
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

  have m := transpose_lift j inj (res i).2 det (by rw [(res i).1]; exact (s i).2.1)
  have nz (l : Ix) (h : P i left l ≠ 0) : Z i left l ≠ 0 := by
    intro z
    have e : X i left l = 0 := inj (z.trans (map_zero j).symm)
    exact h (by rw [← trans,e,map_zero])
  exact ⟨complex_point sj,m,fun l => nz _ ((s i).2.2.1 l),nz _ (s i).2.2.2.1⟩

variable {d : Ix → ℂ}
theorem complex_twenty_seven (res : ∀ K : Type, [Field K] → [CharP K 1009] →
    [IsAlgClosed K] → Supplies K) (v : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin 27 → ComplexMat 4, Function.Injective (fun i => Z i left left) ∧
      ∀ i, GoodSeed d (Z i) := by
  obtain ⟨u,a,X,l,h⟩ := independent_twenty_seven res
  obtain ⟨f,e⟩ := Series.conjugate a v
  refine ⟨fun i => (X i).map f,f.injective.comp l,fun i =>
    ⟨Matching.transfer f e (h i).1,?_,?_,?_⟩⟩
  · exact congrArg f.toRingHom.mapMatrix (h i).2.1
  · intro j
    exact (map_ne_zero_iff f f.injective).mpr ((h i).2.2.1 j)
  · exact (map_ne_zero_iff f f.injective).mpr (h i).2.2.2

theorem no_mirror {X : ComplexMat 4} (p : GoodSeed d X) (g : Masks) :
    mirror X ≠ spin g X := by
  intro h
  have a := congrArg (fun Y : ComplexMat 4 => Y left (.inl 1)) h
  have b := congrArg (fun Y : ComplexMat 4 => Y left nextIx) h
  have z : sg g left = 1 := by simp [sg,left,Pencil.halfIdx,bits,Census.sign]
  have q : sg g nextIx = sg g (.inl 1) := rfl
  simp only [mirror,mul_diagonal,diagonal_mul,spin_entry,q,z,one_mul] at a b
  have u : sg g (.inl 1) = 1 := by
    apply mul_left_cancel₀ (show X left (.inl 1) ≠ 0 from p.2.2.1 0)
    simpa [parity,left] using a.symm
  rw [u] at b
  have k : -X left nextIx = X left nextIx := by
    simpa [parity,left,nextIx] using b
  exact p.2.2.2 (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp k.symm))

theorem count (res : ∀ K : Type, [Field K] → [CharP K 1009] →
    [IsAlgClosed K] → Supplies K) (v : AlgebraicIndependent ℚ d) : 27 ≤ Census32.V d := by
  obtain ⟨X,b,h⟩ := complex_twenty_seven res v
  let a (i) : SymReg d := ⟨⟨⟨X i,(h i).1⟩,support_free (h i).2.2.1⟩,(h i).2.1⟩
  let t (i) : (symExtra d).Other := ⟨a i,by
    rintro ⟨g,e⟩
    exact no_mirror (h i) g (congrArg (fun y : SymReg d => y.val.val.val) e)⟩
  let f (i) : (symExtra d).Unlabeled := Quotient.mk _ (t i)
  have hi : Function.Injective f := by
    intro i j k
    obtain ⟨g,p⟩ := Quotient.exact k
    apply b
    have z := congrArg (fun y : (symExtra d).Other => y.val.val.val.val left left) p
    change ((symExtra d).onR g (a j)).val.val.val left left = X i left left at z
    unfold Extra.onR at z
    split at z
    · change spin g.1 (X j) left left = X i left left at z
      rw [spin_entry,mul_right_comm,show sg g.1 left*sg g.1 left=1 from Census.sign_square _,one_mul] at z
      exact z.symm
    · change spin g.1 (mirror (X j)) left left = X i left left at z
      rw [spin_entry,mul_right_comm,show sg g.1 left*sg g.1 left=1 from Census.sign_square _,one_mul] at z
      simpa [mirror,parity,left] using z.symm
  simpa only [Census32.V,Nat.card_fin] using Nat.card_le_card_of_injective _ hi
end SP03.Triple.FourSplit.FlowOrbit.Symmetric

