module
public import SP03.OrbitScores

/-! A finite dimension obstruction in the smaller polynomial ring. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Compress
open Matrix PrimeLift PrimeFiber MvPolynomial Module
variable {m : ℕ} {K : Type} [Field K]

open Window SP03.Certificate Submodule
variable {ι : Type} {d : ℕ}

def word (K : Type) [Field K] (s : Sym (Option ι) d) : P ι K :=
  ((s : Multiset (Option ι)).map (fun i => i.elim 1 X)).prod

theorem word_span (d : ℕ) : words ι K d ≤ span K (Set.range (word (ι:=ι) (d:=d) K)) := by
  induction d with
  | zero =>
    apply span_le.mpr
    rintro _ (rfl : _ = 1)
    exact subset_span ⟨Sym.nil,rfl⟩
  | succ d ih =>
    let B := span K (Set.range (word (ι:=ι) (d:=d+1) K))
    have mul {p : P ι K} (h : p ∈ words ι K d) (i : Option ι) : i.elim 1 X * p ∈ B := by
      have b := ih h
      clear h
      induction b using Submodule.span_induction with
      | mem x h =>
        obtain ⟨s,rfl⟩ := h
        exact subset_span ⟨Sym.cons i s,by simp only [word,Sym.coe_cons,Multiset.map_cons,Multiset.prod_cons]⟩
      | zero => rw [mul_zero]; exact B.zero_mem
      | add x y _ _ u v => rw [mul_add]; exact B.add_mem u v
      | smul c x _ u => rw [mul_smul_comm]; exact B.smul_mem _ u
    apply grow_le
    · intro p h
      simpa using mul h none
    exact fun i _ h => mul h (some i)

theorem size [Fintype ι] (d : ℕ) : finrank K (words ι K d) ≤ (Fintype.card ι + d).choose d := by
  classical
  let u := word (ι:=ι) (d:=d) K
  have t := finrank_range_le_card (R:=K) u
  rw [Sym.card_sym_eq_choose,Fintype.card_option,show Fintype.card ι+1+d-1=Fintype.card ι+d by omega] at t
  let : Module.Finite K (span K (Set.range u)) := Module.Finite.iff_fg.mpr (fg_span (Set.finite_range u))
  exact (Submodule.finrank_mono (word_span d)).trans t

namespace Chart
variable (t : Chart (sparse m))

def through (d : ℕ) : Submodule (Coeff m) t.RingOf :=
  (words (Reduced m) (Coeff m) d).map (SP03.Certificate.proj t.rows).toLinearMap

theorem bounded (d : ℕ) : finrank (Coeff m) (t.through d) ≤ (2*m*m+d).choose d := by
  let : Module.Finite (Coeff m) (words (Reduced m) (Coeff m) d) := Module.Finite.iff_fg.mpr (fg_words _)
  have a := size (ι:=Reduced m) (K:=Coeff m) d
  rw [Fintype.card_fin] at a
  exact (finrank_map_le (SP03.Certificate.proj t.rows).toLinearMap _).trans a

def deficit (d : ℕ) := finrank (Coeff m) (t.RingOf ⧸ t.through d)

theorem decomposition (d : ℕ) :
    t.deficit d + finrank (Coeff m) (t.through d)=edDegree m := by
  let : Module.Finite (Coeff m) t.RingOf := t.finite
  exact (t.through d).finrank_quotient_add_finrank.trans t.length

theorem spanning (d h : ℕ) (v : t.score (d+1) h=t.score d h) :
    edDegree m ≤ (2*m*m+d).choose d := by
  have e := t.fixed_upper v
  let A := words (Reduced m) (Coeff m) d
  let R := Window.rows t.rows h
  let : Module.Finite (Coeff m) A := Module.Finite.iff_fg.mpr (fg_words _)
  let : Module.Finite (Coeff m) R := Module.Finite.iff_fg.mpr (fg_rows _)
  have a := A.finrank_sup_add_finrank_inf_eq R
  have b := size (ι:=Reduced m) (K:=Coeff m) d
  rw [Fintype.card_fin] at b
  change finrank (Coeff m) A ≤ _ at b
  change edDegree m ≤ finrank (Coeff m) ↥(A⊔R)-finrank (Coeff m) R at e
  omega

theorem quartic_stop (c : Chart (sparse 4)) (h : ℕ) (e : c.score 5 h=c.score 4 h) :
    edDegree 4≤58905 ∧ ¬∀ m, 1≤m → GenericCount m (prediction m) := by
  have a : edDegree 4≤58905 := (c.spanning 4 h e).trans (by decide)
  exact ⟨a,sparse_disproof (by rw [sparse_dimension]; omega)⟩

theorem four_gap (c : Chart (sparse 4)) :
    finrank (Coeff 4) (c.through 4)≤58905 ∧
    (GenericCount 4 65664 → 6759≤c.deficit 4) ∧
    (c.deficit 4≤6758 → ¬∀ m, 1≤m → GenericCount m (prediction m)) := by
  have k : finrank (Coeff 4) (c.through 4)≤58905 :=
    (c.bounded 4).trans (by decide)
  have h := c.decomposition 4
  refine ⟨k,fun a => ?_,fun b => sparse_disproof ?_⟩
  · rw [generic_iff_degree] at a
    omega
  rw [sparse_dimension]
  omega

end Chart

end SP03.Series.Gauge.Plane.Pole.Compress
end
