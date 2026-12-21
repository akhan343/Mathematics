module
public import SP03.FirstEliminant
public import SP03.Inversion
public import SP03.SymmetryBound

/-! Interface to the Euler characteristic calculation. The incidence
identity for the central counts remains an explicit input. -/
@[expose] public section
noncomputable section
namespace SP03.Series
variable {m : ℕ} {C : ℕ → ℤ}

def coneData (m : ℕ) (C : ℕ → ℤ) :=
  ∀ r, 1 ≤ r → r ≤ m → (centreCount m r : ℤ)=cone m r C

theorem degree_of_cones (h : coneData m C) : (edDegree m : ℤ)=branchSum m C := by
  rw [degree_centre,Fin.sum_univ_succ,Fin.val_zero,(end_counts m).1,Nat.sub_zero,
      Nat.mul_one,branchSum,Finset.sum_range]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [Fin.val_succ,h (i.val+1) (Nat.succ_pos _) i.isLt]

theorem degree_of_open (hm : 1 ≤ m) (h : coneData m C) :
    (edDegree m : ℤ)=2^m+(-1:ℤ)^(m-1)*C m :=
  (degree_of_cones h).trans (collapse m hm C)

theorem degree_of_bundle (hm : 1 ≤ m) (h : coneData m C) :
    (edDegree m : ℤ)=2^m+(-1:ℤ)^(m-1)*
      ∑ i ∈ Finset.range m, invWeight (m-(i+1))*bundle m (i+1) C :=
  (degree_of_cones h).trans (degree_from_bundles m hm C)

theorem four_bundle_identity (h : coneData 4 C) :
    (edDegree 4 : ℤ)=16-(bundle 4 4 C-4*bundle 4 3 C+48*bundle 4 2 C-1216*bundle 4 1 C) := by
  rw [degree_of_open (by decide) h]
  norm_num [bundle,Finset.sum_range_succ,Nat.choose]
  ring

def fourResidues (p : ℕ) (C : ℕ → ℤ) :=
  BundleResidues p (bundle 4 1 C) (bundle 4 2 C) (bundle 4 3 C) (bundle 4 4 C)

theorem one_modulus (h : coneData 4 C) (a : fourResidues 100000007 C) :
    ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  intro w
  have k := degree_mod a (four_bundle_identity h)
  rw [(generic_iff_degree.mp (w 4 (by decide))).trans different.1] at k
  exact absurd k (by decide)

theorem two_moduli (h : coneData 4 C)
    (a : fourResidues 100000007 C) (b : fourResidues 200000033 C) :
    GenericCount 4 31392 ∧ ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) :=
  ⟨rank_four_from_two_residues _ _ _ _ (four_bundle_identity h) a b,one_modulus h a⟩

theorem four_table_suffices (h : coneData 4 openFour) :
    GenericCount 4 31392 ∧ ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  have k := degree_of_open (by decide) h
  norm_num [openFour] at k
  have e : GenericCount 4 31392 := generic_iff_degree.mpr (by exact_mod_cast k)
  exact ⟨e,incompatible e⟩

end SP03.Series
end
