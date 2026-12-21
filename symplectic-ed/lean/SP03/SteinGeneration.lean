module
public import SP03.SteinFractions

/-! The independent graph entries rationally generate the saturated quotient. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

variable {B : Type} [CommRing B]

def graph (b c Y : Block m B) : Triple m → B :=
  Sum.elim (fun i => b i.1 i.2) (Sum.elim (fun i => c i.1 i.2) (fun i => Y i.1 i.2))

theorem graph_generates (g : ℚ →+* B) (b c d : Block m B) (w : Slot m → B)
    (e : evaluate b c d w=0) :
    let S := fractions g (graph b c (read w))
    (∀ i, graph b c d i ∈ S) ∧ ∀ j, w j ∈ S := by
  let S := fractions g (graph b c (read w))
  let b' : Block m S := of fun i j => ⟨b i j,var_mem g (graph b c (read w)) (.inl (i,j))⟩
  let c' : Block m S := of fun i j => ⟨c i j,var_mem g (graph b c (read w)) (.inr (.inl (i,j)))⟩
  let Y : Block m S := of fun i j => ⟨read w i j,var_mem g (graph b c (read w)) (.inr (.inr (i,j)))⟩
  have s : den (read w) ∈ S := by
    have h : S.subtype (den Y)=den (read w) := map_den S.subtype Y
    rw [← h]
    exact (den Y).property
  have t (i j) : num b c (read w) i j ∈ S := by
    have h : (num b' c' Y).map S.subtype = num b c (read w) := map_num S.subtype b' c' Y
    rw [← h]
    exact (num b' c' Y i j).property
  have u : w none*den (read w)=1 := sub_eq_zero.mp (congrFun e none)
  have v : w none ∈ S := fraction_inv s ((mul_comm _ _).trans u)
  have rad (i j) : d i j ∈ S := by
    have h : num b c (read w) i j=den (read w)^2*d i j :=
      sub_eq_zero.mp (congrFun e (some (i,j)))
    have z := S.mul_mem (S.pow_mem v 2) (t i j)
    rwa [h,← mul_assoc,← mul_pow,u,one_pow,one_mul] at z
  constructor
  · rintro (i|i|i)
    · exact (b' i.1 i.2).property
    · exact (c' i.1 i.2).property
    · exact rad _ _
  · rintro (_|i)
    · exact v
    · exact (Y i.1 i.2).property

open MvPolynomial
def π (m : ℕ) : MvPolynomial (Slot m) (Base m) →+* RingOf m := Ideal.Quotient.mk (ideal m)
def coeff (m : ℕ) : Base m →+* RingOf m := (π m).comp C
def rat (m : ℕ) : ℚ →+* RingOf m := (coeff m).comp (algebraMap ℚ (Base m))
def components (m : ℕ) (i : Slot m) := π m (X i)
def generators (m : ℕ) :=
  graph ((bs m).map (coeff m)) ((cs m).map (coeff m)) (read (components m))

theorem generation (x : RingOf m) : x ∈ fractions (rat m) (generators m) := by
  have z : evaluate ((bs m).map (coeff m)) ((cs m).map (coeff m)) ((ds m).map (coeff m))
      (components m)=0 := by
    rw [← specialize (coeff m) (bs m) (cs m) (ds m) (components m) (π m)
      (fun _ => rfl) (fun _ => rfl)]
    exact funext fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  obtain ⟨d,v⟩ := graph_generates (rat m) _ _ _ _ z
  have j (i : Triple m) : coeff m (variableAt m i) ∈ fractions (rat m) (generators m) := by
    rcases i with i|i|i
    · exact d (.inl i)
    · exact d (.inr (.inl i))
    · exact d (.inr (.inr i))
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change π m p ∈ fractions (rat m) (generators m)
  induction p using MvPolynomial.induction_on with
  | C z => exact fraction_base (σ:=Triple m) (coeff m) (rat m) (generators m) j z
  | add p q a b => rw [map_add]; exact Subring.add_mem _ a b
  | mul_X p i a => rw [map_mul]; exact Subring.mul_mem _ a (v i)

end SP03.Stein
