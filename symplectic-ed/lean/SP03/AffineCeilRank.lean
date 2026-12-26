module
public import SP03.AffineCeilPairs

/-! All-odd filter dimensions in the simultaneous symmetric and mirror sector.
Relations are written at z=1, but retained only in the specified graded piece. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.AffineCeil
open Matrix Matching Census PrimeLift PrimeFiber MvPolynomial Module

abbrev P := PrimeFiber.Pol 4 ℂ
abbrev Rows := Submodule ℂ P

def project (d : I₄ → ℂ) : P →ₗ[ℂ] P :=
    ∑ g : Masks, chi g • (op d g).subst.toLinearMap

theorem project_apply (d : I₄ → ℂ) (p : P) (Y : M) :
    eval (PrimeFiber.entries Y) (project d p) =
      ∑ g : Masks, chi g * eval (PrimeFiber.entries (spin g Y)) p := by
  rw [← aeval_eq_eval]
  simp only [project,LinearMap.sum_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,
    map_sum,map_smul,smul_eq_mul]
  simp only [aeval_eq_eval,SP03.Odd.Signs.eval_flip]
  rfl

def columns (d : I₄ → ℂ) (S : Rows) (n : ℕ) :=
  (restrictTotalDegree (I₄ × I₄) ℂ n).map (S.mkQ.comp (project d))

theorem inc (d : I₄ → ℂ) (S : Rows) : columns d S 95 ≤ columns d S 96 := by
  apply Submodule.map_mono
  intro p hp
  rw [mem_restrictTotalDegree] at *
  exact hp.trans (by decide)

def inside (d : I₄ → ℂ) (S : Rows) :=
  LinearMap.range (Submodule.inclusion (inc d S))

/-- The two ranks refer to the same space of degree-96 relations. -/
structure Test (d : I₄ → ℂ) (S : Rows) : Prop where
  zero : ∀ X : M, Joint d X → ∀ p ∈ S, eval (PrimeFiber.entries X) p = 0
  whole : finrank ℂ (columns d S 96) ≤ 392
  boundary : 381 ≤ finrank ℂ ((columns d S 96) ⧸ (inside d S))

variable {d : I₄ → ℂ} {S : Rows}

instance finite_columns (d : I₄ → ℂ) (S : Rows) (n : ℕ) :
    Module.Finite ℂ (columns d S n) := by
  unfold columns
  infer_instance

theorem eleven (h : Test d S) : finrank ℂ (columns d S 95) ≤ 11 := by
  have u := (inside d S).finrank_quotient_add_finrank
  have f : finrank ℂ (columns d S 95) = finrank ℂ (inside d S) :=
    (LinearEquiv.ofInjective _ (Submodule.inclusion_injective (inc d S))).finrank_eq
  have a := h.whole
  have b := h.boundary
  omega

abbrev Labels := Fin 9 ⊕ Fin 3

structure Family (d : I₄ → ℂ) (Y : Labels → M) : Prop where
  joint : ∀ i, Joint d (Y i)
  distinct : ∀ i j g, spin g (Y j) = Y i → j=i
  signs : ∀ i g, spin g (Y i) = Y i → chi g = 1

open scoped Classical

theorem isolate (Y : Labels → M) (i : Labels) :
    ∃ p : P, p.totalDegree ≤ 95 ∧
      ∀ j g, eval (PrimeFiber.entries (spin g (Y j))) p =
        if spin g (Y j) = Y i then 1 else 0 := by
  let points := fun x : Labels × Masks => spin x.2 (Y x.1)
  let f := fun Z : M => PrimeFiber.entries Z
  have sep (x : Labels × Masks) : ∃ p : P, p.totalDegree ≤ 1 ∧
      eval (f (Y i)) p = 1 ∧ (points x ≠ Y i → eval (f (points x)) p = 0) := by
    by_cases h : points x = Y i
    · exact ⟨1,by simp,by simp,by simp [h]⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (entries_injective.ne (Ne.symm h))
    refine ⟨C (f (Y i) k - f (points x) k)⁻¹ * (X k - C (f (points x) k)),?_,?_,by simp⟩
    · refine (totalDegree_mul _ _).trans ?_
      simp only [totalDegree_C,zero_add]
      exact (totalDegree_sub _ _).trans (by simp)
    · simp [f,inv_mul_cancel₀ (sub_ne_zero.mpr hk)]
  choose l hl using sep
  let T := (Finset.univ : Finset (Labels × Masks)).erase (i,0)
  refine ⟨∏ x ∈ T, l x,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    apply (Finset.sum_le_sum (s:=T) fun x _ => (hl x).1).trans
    simp [T,Finset.card_erase_of_mem,Labels,show Fintype.card Masks=8 by decide]
  intro j g
  rw [map_prod]
  split
  · rename_i e
    rw [e]
    exact Finset.prod_eq_one fun x _ => (hl x).2.1
  · rename_i h
    have t : (j,g) ≠ (i,(0:Masks)) := by
      intro e
      obtain rfl := (Prod.mk.inj e).1
      obtain rfl := (Prod.mk.inj e).2
      exact h (spin_zero _)
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨t,Finset.mem_univ _⟩) ((hl (j,g)).2.2 h)

theorem no_twelve (h : Test d S) {Y : Labels → M} (u : Family d Y) : False := by
  classical
  let F : P →ₗ[ℂ] (Labels → ℂ) := LinearMap.pi
    (fun i => (aeval (PrimeFiber.entries (Y i)) : P →ₐ[ℂ] ℂ).toLinearMap)
  have k : S ≤ LinearMap.ker F := fun p hp => LinearMap.mem_ker.mpr
    (funext fun i => h.zero (Y i) (u.joint i) p hp)
  let f : columns d S 95 →ₗ[ℂ] (Labels → ℂ) := (S.liftQ F k).comp (columns d S 95).subtype
  have unit (i : Labels) : ∃ b : columns d S 95, ∀ j, f b j = if j=i then 1 else 0 := by
    obtain ⟨p,hp,t⟩ := isolate Y i
    let b : columns d S 95 := ⟨S.mkQ (project d p),p,
      (mem_restrictTotalDegree _ _ _).mpr hp,rfl⟩
    let H := Finset.univ.filter (fun g : Masks => spin g (Y i) = Y i)
    have nz : (H.card:ℂ) ≠ 0 := by
      have a : 0 < H.card := Finset.card_pos.mpr
        ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,spin_zero _⟩⟩
      exact_mod_cast a.ne'
    refine ⟨(H.card:ℂ)⁻¹ • b,fun j => ?_⟩
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change (H.card:ℂ)⁻¹ * eval (PrimeFiber.entries (Y j)) (project d p) = _
    rw [project_apply]
    simp only [t,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    by_cases w : j=i
    · subst j
      rw [ite_eq_left rfl]
      have g : ∑ r ∈ H, chi r = (H.card:ℂ) := by
        calc
          _ = ∑ _ ∈ H, (1:ℂ) :=
            Finset.sum_congr rfl fun r hr => u.signs i r (Finset.mem_filter.mp hr).2
          _ = _ := by simp
      change (H.card:ℂ)⁻¹ * (∑ r ∈ H, chi r) = 1
      rw [g,inv_mul_cancel₀ nz]
    · rw [ite_eq_right w]
      have l : ∀ g, spin g (Y j) ≠ Y i := fun g e => w (u.distinct _ _ _ e)
      simp [l]
  choose b hb using unit
  have sur : Function.Surjective f := by
    intro w
    refine ⟨∑ i, w i • b i,?_⟩
    ext j
    cases j <;> simp [map_sum,Finset.sum_apply,hb]
  have a := LinearMap.finrank_le_finrank_of_surjective sur
  rw [finrank_fintype_fun_eq_card,show Fintype.card Labels = 12 by decide] at a
  have bnd := eleven h
  omega

end SP03.Triple.FourSplit.AffineCeil
