module
public import SP03.PrescribedLift

/-! Exact equivalence of lifts with a finite, unscaled transverse system. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m r : ℕ} {U Z H K P Q : ComplexMat m}

def Solutions (P Q V : ComplexMat m) := {T // TransverseSolution P Q V T}

theorem transverse_spec (a : AlgebraicIndependent ℚ (flat U)) (h : Cut (flipJ Z) P)
    (g : Cut (sharp (flipJ Z)) Q) (x : Above U Z) :
    TransverseSolution P Q (U-Z) (transverse P Q x) := by
  have s := step_at a x
  constructor
  · rw [transverse,compress,← Matrix.mul_assoc,← Matrix.mul_assoc,g.sq]
  · rw [transverse,compress,Matrix.mul_assoc _ P P,h.sq]
  · rw [transverse,compressed_product h g (s.inf.vanish h).1 (s.inf.vanish h).2,
      s.quadratic h,ite_eq_left rfl]
  · rw [transverse,s.reverse_quad h g,ite_eq_left rfl]
  · exact transverse_normal a h g x

theorem transverse_bijection (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (j : DualPair (flipJ Z) K) (p : complement (flipJ Z) K=P)
    (q : complement (sharp (flipJ Z)) (sharp K)=Q) :
    ∃ e : Above U Z ≃ Solutions P Q (U-Z), ∀ x, (e x).val=transverse P Q x := by
  have h := j.cut
  have g := j.adj.cut
  rw [p] at h
  rw [q] at g
  let f : Above U Z → Solutions P Q (U-Z) := fun x => ⟨_,transverse_spec a h g x⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y e
      exact transverse_injective a h g (congrArg Subtype.val e)
    · intro t
      obtain ⟨x,e⟩ := transverse_surjective a c j p q t.property
      exact ⟨x,Subtype.ext e⟩
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩

theorem local_correspondence (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z) :
    ∃ P Q : ComplexMat m, Cut (flipJ Z) P ∧ Cut (sharp (flipJ Z)) Q ∧
      Finite (Solutions P Q (U-Z)) ∧
      ∃ e : Above U Z ≃ Solutions P Q (U-Z), ∀ x, (e x).val=transverse P Q x := by
  obtain ⟨i,w⟩ := central_isotropic c
  obtain ⟨_,j⟩ := dual_pair i w
  obtain ⟨e,b⟩ := transverse_bijection a c j rfl rfl
  let := finite_above a Z
  exact ⟨_,_,j.cut,j.adj.cut,Finite.of_equiv _ e,e,b⟩

/-- Choose a solution space over each central point using only the
complex matrices in the problem, independently of any series lift. -/
def partner (c : central U Z) : ComplexMat m :=
  (dual_pair (central_isotropic c).1 (central_isotropic c).2).choose

def localSystem (c : central U Z) :=
  Solutions (complement (flipJ Z) (partner c))
    (complement (sharp (flipJ Z)) (sharp (partner c))) (U-Z)

theorem local_equiv (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z) :
    Nonempty (Above U Z ≃ localSystem c) := by
  have j : DualPair (flipJ Z) (partner c) :=
    (dual_pair (central_isotropic c).1 (central_isotropic c).2).choose_spec
  obtain ⟨e,_⟩ := transverse_bijection a c j rfl rfl
  exact ⟨e⟩

def labels (U : ComplexMat m) (r : ℕ) :=
  Σ z : Centre U r, localSystem z.property.1

theorem label_equiv (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) :
    Nonempty (Stratum U r ≃ labels U r) := by
  let e : Stratum U r ≃ (Σ z : Centre U r, Above U z.val) :=
    { toFun := fun x => ⟨⟨limit x.val,central_at a x.property.1,x.property.2⟩,x.val,x.property.1,rfl⟩
      invFun := fun z => ⟨z.2.val,z.2.property.1,by rw [z.2.property.2,z.1.property.2]⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨Z,h⟩,⟨X,c,k⟩⟩
        dsimp at k
        subst Z
        rfl }
  exact ⟨e.trans (Equiv.sigmaCongrRight fun z => (local_equiv a z.property.1).some)⟩

theorem label_count (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) :
    Nonempty (labels U r ≃ Fin (weight m r)) := by
  obtain ⟨e⟩ := label_equiv a r
  obtain ⟨f⟩ := weight_spec a r
  exact ⟨e.symm.trans f⟩

theorem label_card (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) :
    Nat.card (labels U r) = weight m r := by
  obtain ⟨e⟩ := label_count a r
  rw [Nat.card_congr e,Nat.card_fin]

theorem degree_labels (a : AlgebraicIndependent ℚ (flat U)) (d : ℕ) :
    GenericCount m d ↔ d = ∑ i : Fin (m+1), Nat.card (labels U i.val) := by
  simp only [label_card a]
  rw [generic_iff_degree,eq_comm,Fin.sum_univ_succ,Fin.val_zero,(degree_by_rank m).1,
    (degree_by_rank m).2]
  rfl

theorem rank_four_labels {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (d : ℕ) :
    GenericCount 4 d ↔
      d = 80 + Nat.card (labels U 2) + Nat.card (labels U 3) + Nat.card (Centre U 4) := by
  rw [label_card a,label_card a,rank_four_final_reduction a]

end SP03.Series
end
