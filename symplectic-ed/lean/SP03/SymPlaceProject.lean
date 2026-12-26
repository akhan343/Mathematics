module
public import SP03.SymPlace
public import SP03.SymmetricCutCeiling

/-! The three-sign projector has integral coefficients. A spanning list for the
projected quotient over a prime field works over any extension field. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place
open Matrix MvPolynomial PrimeFiber PrimeLift Module
set_option maxHeartbeats 1500000

variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]
abbrev polys (R : Type) [CommRing R] := PrimeFiber.Pol 4 R

def firstSign (R : Type) [CommRing R] (i : I) : R :=
  if Pencil.halfIdx i = 2 then -1 else 1

def flip (e : I → R) : polys R →ₐ[R] polys R :=
  aeval fun i : Entry 4 => (C (e i.1) * X i * C (e i.2) : polys R)

def tr (R : Type) [CommRing R] : polys R →ₐ[R] polys R :=
  aeval fun i : Entry 4 => (X (i.2,i.1) : polys R)

def cut (R : Type) [CommRing R] : polys R →ₗ[R] polys R :=
  (LinearMap.id - (flip (Triple.parity R)).toLinearMap).comp
    ((LinearMap.id - (tr R).toLinearMap).comp (LinearMap.id - (flip (firstSign R)).toLinearMap))

theorem map_flip (f : R →+* S) (e : I → R) (q : polys R) :
    MvPolynomial.map f (flip e q) = flip (f ∘ e) (MvPolynomial.map f q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [flip]
  | add _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]
  | mul_X q i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul]
    simp only [flip,aeval_X,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,Function.comp_apply]

theorem map_tr (f : R →+* S) (q : polys R) :
    MvPolynomial.map f (tr R q) = tr S (MvPolynomial.map f q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [tr]
  | add _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]
  | mul_X q i h =>
    rw [map_mul,map_mul,h,map_mul,map_mul]
    simp only [tr,aeval_X,MvPolynomial.map_X]

theorem map_cut (f : R →+* S) (q : polys R) :
    MvPolynomial.map f (cut R q) = cut S (MvPolynomial.map f q) := by
  have e : f ∘ firstSign R = firstSign S := by
    funext i
    simp [firstSign,apply_ite f]
  have b : f ∘ (Triple.parity R : I → R) = Triple.parity S := by
    funext i
    cases i <;> simp [Triple.parity]
  simp only [cut,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,AlgHom.toLinearMap_apply,
    map_sub,map_flip,map_tr,e,b]

theorem projected (x : Params) (q : polys ℂ) :
    Q x (cut ℂ q) = anti x (Q x q) := by
  have s : flip (firstSign ℂ) = (sign x).subst := by
    ext i : 1
    rw [flip,aeval_X,Odd.Signs.subst,aeval_X,PrimeFiber.entries,Odd.Signs.entry]
    rfl
  unfold cut
  rw [s]
  exact project_cls _

def projector (x : Params) : A x →ₗ[ℂ] A x :=
  (LinearMap.id - (mu x).toLinearMap).comp
    ((LinearMap.id - (tau x).toLinearMap).comp (LinearMap.id - (sigma x).toLinearMap))

theorem in_joint (x : Params) (y : A x) : projector x y ∈ joint x := by
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (ideal (data x)) y
  obtain ⟨d,h⟩ := Window.exhaustive (Submodule.span ℂ ({1} : Set (polys ℂ))) q
    (Submodule.subset_span (Set.mem_singleton 1))
  rw [mul_one] at h
  have a := (projected_in (x:=x) h).2
  rw [project_cls] at a
  exact a

section
variable {K L : Type} [Field K] [Field L]

def RankAtMost (U : Mat 4 K) (n : ℕ) : Prop :=
  ∃ b : Fin n → polys K, ∀ q : polys K,
    cls U (cut K q) ∈ Submodule.span K (Set.range fun i => cls U (b i))

theorem extend (f : K →+* L) {U : Mat 4 K} (h : RankAtMost U n) :
    RankAtMost (f.mapMatrix U) n := by
  obtain ⟨b,t⟩ := h
  let V := f.mapMatrix U
  let T := Submodule.span L (Set.range fun i => cls V (MvPolynomial.map f (b i)))
  have lift (q : polys K) : cls V (cut L (MvPolynomial.map f q)) ∈ T := by
    have v := t q
    rw [Submodule.mem_span_range_iff_exists_fun] at v
    obtain ⟨c,g⟩ := v
    let r := ∑ i, C (c i) * b i
    have z : r - cut K q ∈ ideal U := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change cls U (r - cut K q) = 0
      simp only [r,map_sub,map_sum,← MvPolynomial.smul_eq_C_mul,map_smul,g,sub_self]
    have a := Ideal.mem_map_of_mem (MvPolynomial.map f) z
    rw [map_ideal,map_sub,map_cut] at a
    have l : cls V (MvPolynomial.map f r) = cls V (cut L (MvPolynomial.map f q)) := by
      rw [← sub_eq_zero,← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr a
    rw [← l]
    simp only [r,map_sum,map_mul,MvPolynomial.map_C]
    simp only [← map_mul (cls _),← MvPolynomial.smul_eq_C_mul,map_smul]
    exact T.sum_mem fun i _ => T.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  refine ⟨fun i => MvPolynomial.map f (b i),fun q => ?_⟩
  rw [q.as_sum,map_sum,map_sum]
  refine T.sum_mem fun s _ => ?_
  rw [monomial_eq,← MvPolynomial.smul_eq_C_mul,map_smul,map_smul]
  apply T.smul_mem
  simpa only [Finsupp.prod,map_prod,map_pow,MvPolynomial.map_X] using lift (∏ i ∈ s.support, X i ^ s i)

end

end SP03.SymmetricCut.Place
end
