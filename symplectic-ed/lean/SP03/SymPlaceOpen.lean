module
public import SP03.SymPlaceSpread

/-! The single-datum criterion is attainable with the generic joint rank on
one open of the parameter space, uniformly in all odd characteristics. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place
open Matrix MvPolynomial PrimeFiber PrimeLift Module
set_option maxHeartbeats 1600000

variable {K : Type} [Field K] {n m : ℕ} {z : Label → K}

def spanList (U : Mat 4 K) (b : Fin n → polys K) :=
  Submodule.span K (Set.range fun i => cls U (b i))

theorem stable_project {U : Mat 4 K} (e : U = data z) (u : IsUnit (2:K)) (b : Fin m → polys K) (c : Fin n → polys K)
    (h : cls U 1 ∈ spanList U b)
    (t : ∀ i j, cls U (b i * X j) ∈ spanList U b)
    (w : ∀ i, cls U (cut K (b i)) ∈ spanList U c) :
    RankAtMost U n := by
  let V := spanList U b
  have v (q : polys K) : cls U q ∈ V := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [show (C a : polys K)=a • 1 by rw [MvPolynomial.smul_eq_C_mul,mul_one],map_smul]
      exact V.smul_mem _ h
    | add _ _ l r => rw [map_add]; exact V.add_mem l r
    | mul_X q j e =>
      unfold V spanList at e
      rw [Submodule.mem_span_range_iff_exists_fun] at e
      obtain ⟨a,l⟩ := e
      rw [map_mul,← l,Finset.sum_mul]
      refine V.sum_mem (fun i _ => ?_)
      rw [smul_mul_assoc,← map_mul]
      exact V.smul_mem _ (t i j)
  refine ⟨c,fun q => ?_⟩
  have e := v q
  unfold V spanList at e
  rw [Submodule.mem_span_range_iff_exists_fun] at e
  obtain ⟨a,l⟩ := e
  have r : (∑ i, a i • b i) - q ∈ ideal U := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change cls U _ = 0
    rw [map_sub,map_sum]
    simp only [map_smul,l,sub_self]
  have g : cls U (cut K ((∑ i, a i • b i) - q)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [e] at r ⊢
      exact Compressed.Residue.cut_stable u r)
  simp only [map_sub,map_sum,map_smul,sub_eq_zero] at g
  change cls U (cut K q) ∈ spanList U c
  rw [← g]
  exact (spanList U c).sum_mem fun i _ => (spanList U c).smul_mem _ (w i)

theorem RankAtMost.mono {U : Mat 4 K} (h : RankAtMost U m) (t : m ≤ n) :
    RankAtMost U n := by
  obtain ⟨b,v⟩ := h
  let c (i : Fin n) := if l : i.val < m then b ⟨i.val,l⟩ else 0
  refine ⟨c,fun q => Submodule.span_mono ?_ (v q)⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castLE t,by simp [c]⟩

abbrev symbolicRank := finrank Frac (projectedSpace genericData)

theorem rank_open :
    ∃ F : BaseRing, F ≠ 0 ∧ ∀ (K : Type) [Field K] (z : Label → K),
      IsUnit (2:K) → atParams z F ≠ 0 → RankAtMost (data z) symbolicRank := by
  let := gen_finite
  obtain ⟨b,hb⟩ := generators (⊤ : Submodule Frac (AlgebraAt genericData))
  obtain ⟨c,hc⟩ := generators (projectedSpace genericData)
  obtain ⟨f,nf,t⟩ := spread_one (q:=1) (hb Submodule.mem_top)
  let m := finrank Frac (⊤ : Submodule Frac (AlgebraAt genericData))
  let v (i : Fin m × Entry 4) := b i.1 * X i.2
  obtain ⟨g,ng,s⟩ := spread (q:=v) (fun _ => hb Submodule.mem_top)
  obtain ⟨r,nr,k⟩ := spread (q:=fun i => cut BaseRing (b i)) (b:=c) (fun i => by
    apply hc
    unfold reducePoly
    rw [map_cut]
    exact ⟨MvPolynomial.map ιB (b i),rfl⟩)
  refine ⟨f*g*r,mul_ne_zero (mul_ne_zero nf ng) nr,?_⟩
  intro K _ z u l
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at l
  have h := t K (atParams z) l.1.1
  have j := s K (atParams z) l.1.2
  have w := k K (atParams z) l.2
  simp only [gens,reducePoly,v,map_one (MvPolynomial.map (atParams z)),
    map_mul (MvPolynomial.map (atParams z)),map_X,map_cut] at h j w
  rw [←at_model z]
  exact stable_project (at_model z) u (fun i => MvPolynomial.map (atParams z) (b i))
    (fun i => MvPolynomial.map (atParams z) (c i)) h (fun i l => j (i,l)) w

#print axioms rank_open

end SP03.SymmetricCut.Place
end
