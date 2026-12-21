module
public import SP03.FourExact

/-! An exact count stated on the central matrices rather than their coordinate lists. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

variable {d : Idx m → ℂ} {x : X m}

def FourRows (Z : ComplexMat m) :=
  ∃ S : choices m 4, ∀ i : S.val, ∃ (b : Bool) (j : Idx m), Z (signIndex i.val b) j ≠ 0

def Admissible (Z : ComplexMat m) :=
  ∃ (A B : Thin m 2) (c : Fin 2 → ℂ), Normal Z A B c

def Matrices (d : Idx m → ℂ) :=
  {Z : ComplexMat m // central (diagonal d) Z ∧ Admissible Z ∧ FourRows Z}

theorem rank {Z : ComplexMat m} (h : Admissible Z) : Z.rank=2 := by
  obtain ⟨A,B,c,b⟩ := h
  exact b.rank

theorem row_ne (g : Good (diagonal d) x) (i : Idx m) (l : readV x i 0 ≠ 0) :
    ∃ j, matrix x i j ≠ 0 := by
  by_contra! t
  apply l
  let D := sndM (vec x)*(diagonal (diagP (par x)))⁻¹
  have w : matrix x*D=fstM (vec x) := by
    rw [matrix,Matrix.mul_assoc,show (sndM (vec x))ᵀ*D=1 from back_pair g.left,Matrix.mul_one]
  change fstM (vec x) i 0=0
  rw [← w]
  simp [Matrix.mul_apply,t]

theorem paired {i : Idx m} {j : Idx m} (l : matrix x i j ≠ 0) :
    readV x i ≠ 0 ∨ readV x i.swap ≠ 0 := by
  by_contra! t
  have k : fstM (vec x) i 0=0 := congrFun t.1 0
  have g : fstM (vec x) i 1=0 := by
    have u : (J m ℂ*fstM (vec x)) i.swap 1=0 := congrFun t.2 1
    cases i <;> simpa [(J_apply _ _ _).1,(J_apply _ _ _).2] using u
  exact l (by rw [matrix,Matrix.mul_apply,Fin.sum_univ_two,k,g,zero_mul,zero_mul,zero_add])

theorem occupied_of_rows (b : FourRows (matrix x)) :
    ∃ S : SignedSelection m 4, Occupied (indices S) x := by
  obtain ⟨S,t⟩ := b
  have k (i : S.val) : ∃ a : Bool, readV x (signIndex i.val a) ≠ 0 := by
    obtain ⟨a,j,l⟩ := t i
    rcases paired l with p|p
    · exact ⟨a,p⟩
    · exact ⟨!a,by cases a <;> exact p⟩
  choose f h using k
  let A : SignedSelection m 4 := ⟨S,f⟩
  refine ⟨A,fun i => ?_⟩
  have u : indices A i ∈ selected A := (order A i).property
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp u
  rw [← e]
  exact h j

theorem large_facts (a : AlgebraicIndependent ℚ d) (z : Large d) :
    Good (diagonal d) z.val ∧ FourRows (matrix z.val) := by
  obtain ⟨w,S,t⟩ := z.property
  obtain ⟨_,l,_⟩ := (resolve a S w t)
  have b := ((oriented S).exact a).2 ⟨z.val,t,w⟩
  refine ⟨l,S.1,fun i => ⟨S.2 i,?_⟩⟩
  apply row_ne l
  obtain ⟨j,e⟩ := (mem S _).mpr (sign_index_mem S i)
  rw [← e]
  exact (b.1.2.2.1 j).2.2.2

theorem fibres (a : AlgebraicIndependent ℚ d) :
    Nonempty ((Matrices d × Label 2) ≃ Large d) := by
  choose A B c s using fun z : Matrices d => z.property.2.1
  let F (z : Matrices d × Label 2) : Large d :=
    ⟨_,(((s z.1).change z.2).good z.1.property.1).zero,
      occupied_of_rows (by rw [((s z.1).change z.2).matrix]; exact z.1.property.2.2)⟩
  have inj : Function.Injective F := by
    rintro ⟨z,g⟩ ⟨w,k⟩ e
    have p : z=w := by
      apply Subtype.ext
      exact (((s z).change g).matrix _).symm.trans ((congrArg (fun t => matrix t.val) e).trans
        (((s w).change k).matrix _))
    subst w
    have b : A z*signed g=A z*signed k := congrArg (fun t => fstM (vec t.val)) e
    have l := congrArg (fun M : Thin m 2 => (A z)ᵀ*M) b
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(s z).norm,Matrix.one_mul,Matrix.one_mul] at l
    rw [signed_inj l]
  have sur : Function.Surjective F := by
    intro x
    obtain ⟨g,v⟩ := large_facts a x
    let z : Matrices d := ⟨matrix x.val,g.central,⟨_,_,_,g.normal⟩,v⟩
    obtain ⟨l,p,q,b⟩ := (s z).unique_up_to g.normal
    refine ⟨(z,l),Subtype.ext ?_⟩
    have t := g.repack
    rw [p,q,b] at t
    exact t
  exact ⟨Equiv.ofBijective F ⟨inj,sur⟩⟩

theorem exact_centres (a : AlgebraicIndependent ℚ d) :
    Nonempty (Matrices d ≃ Fin (128*m.choose 4)) := by
  obtain ⟨q⟩ := all_four a
  obtain ⟨f⟩ := fibres a
  let b := f.trans q
  let _ : Fintype (Matrices d × Label 2) := Fintype.ofEquiv _ b.symm
  let _ : Fintype (Matrices d) := Fintype.ofInjective (fun z => ((z,(Equiv.refl _,fun _ => false)) : Matrices d × Label 2))
    (fun _ _ e => (Prod.mk.inj e).1)
  have t := Nat.card_congr b
  rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,label_card] at t
  norm_num [Nat.factorial] at t
  exact ⟨Fintype.equivFinOfCardEq (by omega)⟩

end SP03.Series.Gauge.Slice.Four
end
