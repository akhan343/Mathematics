module
public import SP03.SymmetricCutFilter

/-! Two new degrees with no growth in the joint sign are enough for the whole algebra. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open Module MvPolynomial Window
variable {x : Params} {n : ℕ}

theorem represent {y : A x} (h : y ∈ oddAt x n) :
    ∃ q ∈ (sign x).wordSpace n, Q x q = y := by
  obtain ⟨w,r⟩ := h
  obtain ⟨p,k,e⟩ := w
  change Q x p=y at e
  refine ⟨(2:ℂ)⁻¹ • (sign x).delta p,Submodule.smul_mem _ _ ((sign x).delta_in k),?_⟩
  have s : Q x ((sign x).subst p) = -y := by
    change sigma x (Q x p) = -y
    rw [e,odd_iff.mp r]
  rw [map_smul,Odd.Signs.diff,map_sub,s,e,sub_neg_eq_add,← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)]

theorem word_in {p : PrimeFiber.Pol 4 ℂ} (h : p ∈ (sign x).wordSpace n) :
    Q x p ∈ oddAt x n := by
  refine ⟨⟨p,h.1,rfl⟩,odd_iff.mpr ?_⟩
  change Q x ((sign x).subst p) = -Q x p
  rw [((sign x).negative _).mp h.2,map_neg]

theorem odd_full (e : oddAt x (n+2) ≤ oddAt x n) : oddAt x n = (sign x).odd := by
  let u := sign x
  let R := relations (equations (data x))
  have fg : (u.wordSpace (n+2) ⊓ R).FG :=
    (Module.Finite.iff_fg.mp (u.wordFinite _)).of_le inf_le_left
  obtain ⟨h,r⟩ := Window.truncate (f:=rows (equations (data x))) (increasing _) fg
    (by rw [rows_all]; exact inf_le_right)
  have b : u.wordSpace (n+2) ≤ u.wordSpace n ⊔ u.rowSpace h := by
    intro p k
    obtain ⟨q,t,v⟩ := represent (e (word_in k))
    have l := Submodule.sub_mem _ k (u.word_le (Nat.le_add_right n 2) t)
    have a : p-q ∈ R := Ideal.Quotient.eq_zero_iff_mem.mp
      (show Q x (p-q)=0 by rw [map_sub,v,sub_self])
    exact Submodule.mem_sup.mpr ⟨q,t,p-q,⟨r ⟨l,a⟩,l.2⟩,by abel⟩
  apply le_antisymm inf_le_right
  intro y hy
  obtain ⟨p,t⟩ := Odd.Signs.lift_delta (u:=u) ⟨y,hy⟩
  obtain ⟨q,l,z,a,j⟩ := Submodule.mem_sup.mp (Odd.Signs.spans le_rfl b p)
  have k : Q x z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr a
  change Q x (u.delta p) = y at t
  rw [← j,map_add,k,add_zero] at t
  rw [← t]
  exact word_in l

theorem border (a : AlgebraicIndependent ℚ x)
    (k : finrank ℂ (jointAt x (n+2)) ≤ finrank ℂ (jointAt x n)) :
    finrank ℂ (joint x) = finrank ℂ (jointAt x n) := by
  let := (length a).1
  have w : oddAt x n ≤ oddAt x (n+2) :=
    inf_le_inf (increasing_through x (Nat.le_add_right n 2)) le_rfl
  have l := Submodule.eq_of_le_of_finrank_le w (by rw [at_four a,at_four a]; omega)
  have v := at_four a n
  rw [odd_full l.ge,transpose_half a,mirror_half a] at v
  omega

theorem single_bound (a : AlgebraicIndependent ℚ x) (k : ℕ) :
    finrank ℂ (joint x) ≤ k ↔ finrank ℂ (jointAt x (2*k+2)) ≤ k := by
  let := (length a).1
  refine ⟨fun h => (Submodule.finrank_mono inf_le_right).trans h,fun h => ?_⟩
  by_contra g
  have t (m) (l : m ≤ k+1) : m ≤ finrank ℂ (jointAt x (2*m)) := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      rw [Nat.mul_succ]
      have j : finrank ℂ (jointAt x (2*m)) ≤ finrank ℂ (jointAt x (2*k+2)) :=
        Submodule.finrank_mono (inf_le_inf (increasing_through x (by omega)) le_rfl)
      by_cases v : finrank ℂ (jointAt x (2*m+2)) ≤ finrank ℂ (jointAt x (2*m))
      · have e := border a v
        omega
      have r := ih (by omega)
      omega
  have p := t (k+1) le_rfl
  rw [Nat.mul_succ] at p
  omega

#print axioms border
#print axioms single_bound

end SP03.SymmetricCut
end
