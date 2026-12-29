module
public import TR31.NodeTangent

/-! Given independent tangent spaces, any list of subspaces individually
contained in translates of a tangent space is also generically independent. -/

@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module MvPolynomial
open Transfer (V)

variable {p n : ℕ}

/-- A single tuple achieves generic Jacobian rank and every frame in that
tuple has all its columns independent. -/
theorem best_frames (s : ℕ) (hn : p ≤ n) :
    ∃ x : Param p n s → ℂ, (∀ i, LinearIndependent ℂ (frame x i)) ∧
      secRank p n s ≤ finrank ℂ ↥(⨆ i, wedgeTangent ℂ (frame x i)) := by
  let A : Fin s → Matrix (Fin p) (Fin p) (MvPolynomial (Param p n s) ℂ) :=
    fun j => Matrix.of fun a b => X (j,Fin.castLE hn a,b)
  let a : Param p n s → ℂ := fun t => if t.2.1 = Fin.castLE hn t.2.2 then 1 else 0
  have ha (j) : (eval a).mapMatrix (A j) = 1 := by
    ext i k
    simp [RingHom.mapMatrix_apply,A,a,Matrix.one_apply,(Fin.castLE_injective hn).eq_iff]
  have hd : (∏ j, (A j).det) ≠ 0 := by
    intro h
    have hh := congrArg (eval a) h
    simp only [map_prod,RingHom.map_det,ha,Matrix.det_one,Finset.prod_const_one,map_zero] at hh
    exact one_ne_zero hh
  let M := jacobian (pluckerSum p n s)
  let g := algebraMap (MvPolynomial (Param p n s) ℂ) (GenericField p n s)
  obtain ⟨r,c,h⟩ := exists_minor_of_rank (M.map g)
  rw [← g.map_det_submatrix] at h
  obtain ⟨x,hx,he⟩ := Stationary.Exterior.simultaneous hd
    (show (M.submatrix r c).det ≠ 0 from fun h₀ => h (by rw [h₀,map_zero]))
  refine ⟨x,?_,?_⟩
  · intro j
    rw [map_prod,Finset.prod_ne_zero_iff] at hx
    have ht := hx j (Finset.mem_univ _)
    rw [RingHom.map_det] at ht
    apply LinearIndependent.of_comp (LinearMap.funLeft _ _ (Fin.castLE hn))
    have heq : ((eval x).mapMatrix (A j)).col =
        ⇑(LinearMap.funLeft ℂ ℂ (Fin.castLE hn)) ∘ frame x j := by
      funext i k
      simp [RingHom.mapMatrix_apply,A,frame,Matrix.col]
    rw [← heq]
    exact Matrix.linearIndependent_cols_of_det_ne_zero ht
  rw [← tangentMatrix_rank,← jacobianAt_pluckerSum]
  rw [(eval x).map_det_submatrix] at he
  change (M.map g).rank ≤ (M.map (eval x)).rank
  simpa only [Matrix.rank_of_det_ne_zero he,Fintype.card_fin] using
    (M.map (eval x)).rank_submatrix_le r c

theorem rank_loss {α : Type} [Fintype α] (S T : α → Space p n)
    (h : ∀ a, S a ≤ T a) :
    finrank ℂ ↥(⨆ a, T a) + (∑ a, finrank ℂ (S a)) ≤
      finrank ℂ ↥(⨆ a, S a) + (∑ a, finrank ℂ (T a)) := by
  classical
  rw [← Finset.sup_univ_eq_iSup,← Finset.sup_univ_eq_iSup]
  change finrank ℂ ↥(Finset.univ.sup T) + (∑ a, finrank ℂ (S a)) ≤
      finrank ℂ ↥(Finset.univ.sup S) + (∑ a, finrank ℂ (T a))
  generalize (Finset.univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty,Finset.sup_empty,Finset.sum_empty,Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.sup_insert,Finset.sup_insert,Finset.sum_insert ha,Finset.sum_insert ha]
    have hs : s.sup S ≤ s.sup T := Finset.sup_mono_fun (fun i _ => h i)
    have hi := Submodule.finrank_mono (inf_le_inf (h a) hs)
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (S a) (s.sup S)
    have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (T a) (s.sup T)
    omega

theorem tangent_promotion {α : Type} [Fintype α] (S : α → Space p n)
    (hS : ∀ a, ∃ v : Fin p → V n, LinearIndependent ℂ v ∧ S a ≤ wedgeTangent ℂ v)
    (hp : 0 < p) (hn : p ≤ n)
    (hr : Fintype.card α * (p*(n-p)+1) ≤ secRank p n (Fintype.card α)) :
    Good S (∑ a, finrank ℂ (S a)) := by
  classical
  let e := Fintype.equivFin α
  obtain ⟨x,hx,he⟩ := best_frames (Fintype.card α) hn
  choose v hv hl using hS
  choose g hg using fun a => Transfer.frame_equiv (hv a) (hx (e a))
  let T (a) := wedgeTangent ℂ (frame x (e a))
  have ht (a) : move (g a) (S a) ≤ T a := by
    have h := Submodule.map_mono (f := exteriorPower.map _ (g a).toLinearMap) (hl a)
    change move (g a) (S a) ≤ move (g a) (wedgeTangent ℂ (v a)) at h
    rwa [Transfer.move_tangent,hg] at h
  have hi (a) : Function.Injective ⇑(exteriorPower.map p (g a).toLinearMap) :=
    exteriorPower.map_injective_field (g a).injective
  have hm (a) : finrank ℂ (move (g a) (S a)) = finrank ℂ (S a) :=
    (Submodule.equivMapOfInjective _ (hi a) (S a)).finrank_eq.symm
  have hT (a) : finrank ℂ (T a) = p*(n-p)+1 := by
    simp [T,wedgeTangent_finrank hp (hx _)]
  have hh := rank_loss (fun i => move (g i) (S i)) T ht
  simp only [hm,hT,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hh
  have hl' : (⨆ i, T i) = ⨆ i, wedgeTangent ℂ (frame x i) := e.iSup_congr (fun _ => rfl)
  rw [← hl'] at he
  refine ⟨g,?_⟩
  apply Nat.le_of_add_le_add_right (b:=Fintype.card α * (p*(n-p)+1))
  rw [Nat.add_comm _ (_ * _)]
  exact (Nat.add_le_add_right (hr.trans he) _).trans hh

#print axioms tangent_promotion
end TR31.Orbit
