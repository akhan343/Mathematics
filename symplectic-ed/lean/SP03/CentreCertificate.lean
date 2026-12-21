module
public import SP03.CentreIdeal
public import SP03.Count

/-! The degree of the radical eliminant of a single central point.
The formula counts matrices even though the inverse witness can vary. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m r d : ℕ} {U : ComplexMat m}
    {K : Type} [Field K] [CharZero K] [Algebra K ℂ]

theorem valueProduct_degree (v : Fin d → ℂ) :
    (valueProduct v).natDegree=d := by
  rw [valueProduct,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (v i))]
  simp

theorem valueProduct_root (v : Fin d → ℂ) (i : Fin d) :
    (valueProduct v).IsRoot (v i) := by
  rw [Polynomial.IsRoot.def,valueProduct,Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

omit [CharZero K] in
theorem centre_upper_field (a : AlgebraicIndependent ℚ (flat U)) (A : Mat m K)
    (h : (algebraMap K ℂ).mapMatrix A=U) {p : Polynomial K} (ne : p≠0)
    (c : centreRelation A r p) : centreCount m r ≤ p.natDegree := by
  classical
  rw [relation_iff,h] at c
  obtain ⟨e⟩ := centre_spec a r
  let v := fun i => value U (e.symm i).val
  have i : Function.Injective v := fun s t x => e.symm.injective (Subtype.ext
    (centre_value_injective a (e.symm s).property.1 (e.symm t).property.1 x))
  have b : Finset.univ.image v ⊆ (p.map (algebraMap K ℂ)).roots.toFinset := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero ne)).mpr (c (e.symm j)))
  have l := ((Finset.card_le_card b).trans (Multiset.toFinset_card_le _)).trans (card_roots' _)
  rwa [Finset.card_image_of_injective _ i,Finset.card_univ,Fintype.card_fin,natDegree_map] at l

theorem centre_attained (a : AlgebraicIndependent ℚ (flat U)) (A : Mat m K)
    (h : (algebraMap K ℂ).mapMatrix A=U) (r : ℕ) :
    ∃ p : Polynomial K, p≠0 ∧ centreRelation A r p ∧ p.natDegree=centreCount m r := by
  obtain ⟨e⟩ := centre_spec a r
  obtain ⟨p,k⟩ := centre_product a A h e.symm
  refine ⟨p,?_,?_,?_⟩
  · intro n
    rw [n,Polynomial.map_zero] at k
    exact (monic_prod_X_sub_C _ _).ne_zero k.symm
  · rw [relation_iff,h,k]
    intro z
    obtain ⟨i,rfl⟩ := e.symm.surjective z
    exact valueProduct_root _ i
  · rw [← natDegree_map (algebraMap K ℂ),k,valueProduct_degree]

def genericMatrix (m : ℕ) : Mat m (DataField m) := of fun i j => dataVar m (i,j)

def centralCertificate (m r : ℕ) (p : Polynomial (DataField m)) : Prop :=
  p≠0 ∧ centreRelation (genericMatrix m) r p

theorem central_minimum (m r : ℕ) : IsLeast
    {d | ∃ p : Polynomial (DataField m), centralCertificate m r p ∧ p.natDegree=d}
    (centreCount m r) := by
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨f,k⟩ := embed_data a
  let := f.toAlgebra
  have h : (algebraMap (DataField m) ℂ).mapMatrix (genericMatrix m)=U :=
    Matrix.ext fun i j => k (i,j)
  obtain ⟨p,n,t,e⟩ := centre_attained a _ h r
  refine ⟨⟨p,⟨n,t⟩,e⟩,?_⟩
  rintro _ ⟨q,⟨v,b⟩,rfl⟩
  exact centre_upper_field a _ h v b

theorem centre_upper_iff (m r d : ℕ) : centreCount m r ≤ d ↔
    ∃ p : Polynomial (DataField m), centralCertificate m r p ∧ p.natDegree ≤ d := by
  constructor
  · intro h
    obtain ⟨p,c,k⟩ := (central_minimum m r).1
    exact ⟨p,c,k.le.trans h⟩
  · rintro ⟨p,c,k⟩
    exact ((central_minimum m r).2 ⟨p,c,rfl⟩).trans k

theorem four_upper_iff (d : ℕ) : edDegree 4 ≤ d ↔
    ∃ p q t : Polynomial (DataField 4), centralCertificate 4 2 p ∧ centralCertificate 4 3 q ∧
      centralCertificate 4 4 t ∧ 80+4*p.natDegree+2*q.natDegree+t.natDegree ≤ d := by
  have e := (rank_four_centres _).mp (degree_spec 4)
  constructor
  · intro h
    obtain ⟨p,u,i⟩ := (central_minimum 4 2).1
    obtain ⟨q,v,j⟩ := (central_minimum 4 3).1
    obtain ⟨t,w,k⟩ := (central_minimum 4 4).1
    exact ⟨p,q,t,u,v,w,by omega⟩
  · rintro ⟨p,q,t,u,v,w,l⟩
    have b := (centre_upper_iff 4 2 p.natDegree).mpr ⟨p,u,le_rfl⟩
    have c := (centre_upper_iff 4 3 q.natDegree).mpr ⟨q,v,le_rfl⟩
    have k := (centre_upper_iff 4 4 t.natDegree).mpr ⟨t,w,le_rfl⟩
    omega

theorem central_disproof {p q t : Polynomial (DataField 4)}
    (u : centralCertificate 4 2 p) (v : centralCertificate 4 3 q)
    (w : centralCertificate 4 4 t) (l : 4*p.natDegree+2*q.natDegree+t.natDegree ≤ 65583) :
    ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  intro h
  have k := (generic_iff_degree.mp (h 4 (by decide))).trans different.1
  have z := (four_upper_iff 65663).mpr ⟨p,q,t,u,v,w,by omega⟩
  omega

end SP03.Series
end
