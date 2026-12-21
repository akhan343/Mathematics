module
public import SP03.JetSpotPlace

/-! Root lifting by comparison at two residue classes. Simplicity is unnecessary. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

open PrimeFiber Triple
def Full (s : Place) := ∃ e : ℂ_[p] ≃+* ℂ, ∀ z, e (inc p z) = s.j z

theorem full_place {ι : Type} [Finite ι] {x : ι → ℂ} (a : AlgebraicIndependent ℚ x)
    (v : ι → K) : ∃ s : Place, Full s ∧ ∀ i, At s (x i) (v i) := by
  obtain ⟨e⟩ := complex_iso p
  let j := e.toRingHom.comp (inc p)
  let := characteristic p
  let g := ZMod.castHom (dvd_refl p) (k p)
  choose n t using fun i => Triple.shrink (e.symm (x i))
  let y (i : ι) : O p := ⟨(p:ℂ_[p])^(n i)*e.symm (x i),(mem_iff _).mpr (t i).le⟩
  let u (i : ι) : O p := (v i).val + y i
  have a' : AlgebraicIndependent ℚ (j ∘ u) := by
    have formula (i) : j (y i)=(p:ℂ)^(n i)*x i := by
      change e ((p:ℂ_[p])^(n i)*e.symm (x i))=_
      rw [map_mul,map_pow,map_natCast,e.apply_symm_apply]
    apply Matching.dense_data a
    intro D z i
    have r := z i
    rw [Function.comp_apply,show u i = _ from rfl,map_add,map_natCast,formula,
      ← Nat.cast_pow,map_add,Derivation.leibniz] at r
    have zero (m : ℕ) : D (m:ℂ)=0 := by
      rw [← map_natCast (algebraMap ℚ ℂ) m,Derivation.map_algebraMap]
    rw [zero,zero,smul_zero,add_zero,zero_add,smul_eq_mul] at r
    exact (mul_eq_zero.mp r).resolve_left
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  obtain ⟨f,q⟩ := conjugate a' a
  let s : Place := ⟨f.toRingHom.comp j,g,f.injective.comp (e.injective.comp Subtype.val_injective)⟩
  refine ⟨s,⟨e.trans f,fun _ => rfl⟩,fun i => ⟨u i,q i,?_⟩⟩
  have z : red p (y i)=0 := (small _).mpr (t i)
  change red p ((v i).val+y i) = g (v i)
  rw [map_add,z,add_zero,map_natCast,← map_natCast g,ZMod.natCast_zmod_val]

variable {s : Place} {a b : K} {x y : ℂ}

theorem At.same (u : At s x a) (v : At s x b) : a=b := by
  obtain ⟨r,e,f⟩ := u
  obtain ⟨t,j,k⟩ := v
  have g := s.inj (e.trans j.symm)
  exact s.g.injective (f.symm.trans (g.symm ▸ k))

theorem small_unit {s : Place} {e : ℂ_[p] ≃+* ℂ} (r : ∀ z, e (inc p z)=s.j z)
    (t : At s x a) : ‖e.symm x‖ ≤ 1 ∧ (‖e.symm x‖ < 1 ↔ a=0) := by
  obtain ⟨u,h,g⟩ := t
  rw [← h,← r,e.symm_apply_apply]
  exact ⟨bound u,by rw [← small,g,map_eq_zero_iff s.g s.g.injective]⟩

theorem residue_root (f : Full s) (u : At s x a) (v : At s y b)
    (P : Polynomial ℂ) (zero : At s (P.eval x) 0)
    {c : K} (hit : At s (P.eval y) c) (nc : c ≠ 0) :
    ∃ z : ℂ, At s z a ∧ P.eval z = 0 := by
  obtain ⟨e,r⟩ := f
  have ne : P ≠ 0 := fun t => hit.ne nc (by rw [t,Polynomial.eval_zero])
  by_contra! bad
  have l (z : ℂ) (m : z ∈ P.roots) : ‖e.symm (y-z)‖ ≤ ‖e.symm (x-z)‖ := by
    have w : 1 ≤ ‖e.symm (x-z)‖ := by
      by_contra! h
      let t : O p := ⟨e.symm (x-z),(mem_iff _).mpr h.le⟩
      have g : At s (x-z) 0 := ⟨t,by rw [← r]; exact e.apply_symm_apply _,
        by rw [map_zero]; exact (small t).mpr h⟩
      have j := u.sub g
      rw [sub_sub_cancel,sub_zero] at j
      exact bad z j ((Polynomial.mem_roots ne).mp m)
    rw [show y-z = y-x+(x-z) by abel,map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((small_unit r (v.sub u)).1.trans w) le_rfl)
  have m : ‖e.symm (P.eval y)‖ ≤ ‖e.symm (P.eval x)‖ := by
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots,(IsAlgClosed.splits P).eval_eq_prod_roots,
      map_mul,map_mul,norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    generalize g : P.roots = S at *
    clear g
    induction S using Multiset.induction_on with
    | empty => exact le_rfl
    | @cons z S ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,map_mul,norm_mul]
      exact mul_le_mul (l z (Multiset.mem_cons_self _ _))
        (ih (fun z m => l z (Multiset.mem_cons_of_mem m))) (norm_nonneg _) (norm_nonneg _)
  exact nc ((small_unit r hit).2.mp (m.trans_lt ((small_unit r zero).2.mpr rfl)))

#print axioms residue_root

end SP03.Series.JetSpot
end
