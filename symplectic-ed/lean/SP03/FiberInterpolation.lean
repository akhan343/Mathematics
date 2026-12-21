module
public import SP03.FiberLattice

/-! Interpolation with integral numerators and a rank bound that permits collisions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
open MvPolynomial PrimeFiber
variable {m n k : ℕ}


def extendVec (y : Fin n → integral) : Fin n → F := fun i => ↑(y i)

theorem extend_span (w : Fin k → Fin n → integral) (y : Fin n → integral)
    (h : y ∈ Submodule.span (↥integral) (Set.range w)) :
    extendVec y ∈ Submodule.span F (Set.range (extendVec ∘ w)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at h ⊢
  obtain ⟨c,rfl⟩ := h
  refine ⟨extendVec c,?_⟩
  ext i : 1
  simp [extendVec,Finset.sum_apply]

theorem integral_separator (x : Entry m → Fin n → integral)
    (s : Function.Injective fun i => (fun a => x a i)) (i : Fin n) :
    ∃ p, Ev x p i ≠ 0 ∧ ∀ j, i≠j → Ev x p j=0 := by
  have v (j : Fin n) : ∃ p, Ev x p i ≠ 0 ∧ (i≠j → Ev x p j=0) := by
    by_cases t : i=j
    · exact ⟨1,by simp,by simp [t]⟩
    obtain ⟨a,h⟩ := Function.ne_iff.mp (s.ne t)
    exact ⟨X a-C (x a j),by simpa [Ev] using sub_ne_zero.mpr h,by simp [Ev]⟩
  choose p u using v
  refine ⟨∏ j,p j,?_,?_⟩
  · rw [map_prod,Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (u j).1
  · intro j t
    rw [map_prod,Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((u j).2 t)

theorem lattice_rank {x : Entry m → Fin n → integral}
    (s : Function.Injective fun i => (fun a => x a i))
    {w : Fin k → Fin n → integral} (h : lattice x ≤ Submodule.span (↥integral) (Set.range w)) :
    n≤k := by
  let S := Submodule.span F (Set.range (extendVec ∘ w))
  have l (i : Fin n) (v : F) : Pi.single i v ∈ S := by
    obtain ⟨p,u,t⟩ := integral_separator x s i
    have b : extendVec (Ev x p) i ≠ 0 :=
      fun e => u (Subtype.ext e)
    have e : (v / extendVec (Ev x p) i) • extendVec (Ev x p) = Pi.single i v := by
      funext j
      by_cases z : j=i
      · subst j
        rw [Pi.single_eq_same,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ b]
      simp [z,extendVec,t j (Ne.symm z)]
    rw [← e]
    exact S.smul_mem _ (extend_span w _ (h (lattice_mem x p)))
  have a : S=⊤ := by
    apply top_unique
    intro y _
    have r : ∑ i, (Pi.single i (y i) : Fin n → F)=y := by
      ext j : 1
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← r]
    exact S.sum_mem fun i _ => l _ _
  have u : Module.finrank F S≤Fintype.card (Fin k) := finrank_range_le_card (extendVec ∘ w)
  rw [a] at u
  simpa using u

end Pole

end SP03.Series.Gauge.Plane
end

