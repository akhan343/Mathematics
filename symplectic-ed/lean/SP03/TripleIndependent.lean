module
public import SP03.TripleCheck

/-! An algebraically independent diagonal with prescribed prime-field residues. -/
@[expose] public section
noncomputable section
namespace SP03.Triple
open Matrix PrimeLift PrimeFiber Matching

open Filter Topology
variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem shrink (x : ℂ_[p]) : ∃ n : ℕ, ‖(p:ℂ_[p])^n*x‖ < 1 := by
  have u : ‖(p:ℂ_[p])‖ < 1 := by
    have z : red p p=0 := by rw [map_natCast,red_p]
    simpa only [map_natCast] using (small _).mp z
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) u).mul_const ‖x‖
  rw [zero_mul] at l
  obtain ⟨n,a⟩ := (l.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).exists
  exact ⟨n,by rw [norm_mul,norm_pow]; exact a⟩

theorem lift_data [Finite ι] (v : ι → ZMod p) :
    ∃ (u : ι → O p) (j : O p →+* ℂ) (g : ZMod p →+* k p),
      Function.Injective j ∧ AlgebraicIndependent ℚ (j ∘ u) ∧ ∀ i, red p (u i)=g (v i) := by
  obtain ⟨x,a,_,_⟩ := independent_on_open (P:=fun _ : ι → ℂ => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨e⟩ := complex_iso p
  let j := e.toRingHom.comp (inc p)
  let := characteristic p
  let g := ZMod.castHom (dvd_refl p) (k p)
  choose n t using fun i => shrink (e.symm (x i))
  let y (i : ι) : O p := ⟨(p:ℂ_[p])^(n i)*e.symm (x i),(mem_iff _).mpr (t i).le⟩
  let u (i : ι) : O p := (v i).val + y i
  refine ⟨u,j,g,e.injective.comp Subtype.val_injective,?_,?_⟩
  · have formula (i) : j (y i)=(p:ℂ)^(n i)*x i := by
      change e ((p:ℂ_[p])^(n i)*e.symm (x i))=_
      rw [map_mul,map_pow,map_natCast,e.apply_symm_apply]
    apply dense_data a
    intro D z i
    have r := z i
    rw [Function.comp_apply,show u i = _ from rfl,map_add,map_natCast,formula,
      ← Nat.cast_pow,map_add,Derivation.leibniz] at r
    have zero (m : ℕ) : D (m:ℂ)=0 := by
      rw [← map_natCast (algebraMap ℚ ℂ) m,Derivation.map_algebraMap]
    rw [zero,zero,smul_zero,add_zero,zero_add,smul_eq_mul] at r
    exact (mul_eq_zero.mp r).resolve_left
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  · intro i
    have z : red p (y i)=0 := (small _).mpr (t i)
    change red p ((v i).val+y i) = g (v i)
    rw [map_add,z,add_zero,map_natCast,← map_natCast g,ZMod.natCast_zmod_val]

end SP03.Triple
