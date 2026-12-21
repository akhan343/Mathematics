module
public import SP03.DiagonalTransport
public import SP03.SignedSelection
public import SP03.ValueDiscriminant

/-! An unconditional lower bound for every rank of the central fibre. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m r : ℕ} {U : ComplexMat m}

def lostSquares (S : Finset (Idx m)) : MvPolynomial (Entry m) ℚ :=
  ∑ i, if i ∈ S then 0 else MvPolynomial.X (i,i)^2

theorem lostSquares_eval (W : ComplexMat m) (S : Finset (Idx m)) :
    MvPolynomial.aeval (flat W) (lostSquares S) = dropped S W.diag := by
  unfold lostSquares dropped
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [flat]

theorem lostSquares_single (S : Finset (Idx m)) (k : Idx m) :
    MvPolynomial.aeval (fun i : Entry m => if i.1=k then (1:ℂ) else 0) (lostSquares S) =
      if k ∈ S then 0 else 1 := by
  unfold lostSquares
  rw [map_sum, Finset.sum_eq_single k]
  · split <;> simp
  · intro j _ ne
    split <;> simp [ne]
  · simp

theorem different_losses (a : AlgebraicIndependent ℚ (flat U)) :
    Function.Injective (fun S => dropped S U.diag) := by
  intro S T h
  have v : lostSquares S = lostSquares T :=
    a (by rw [lostSquares_eval,lostSquares_eval]; exact h)
  ext k
  have w := (lostSquares_single S k).symm.trans (by rw [v,lostSquares_single])
  split at w <;> split at w <;> simp_all

def selectionValue (U : ComplexMat m) (A : SignedSelection m r) := dropped (selected A) U.diag

theorem diagonal_values (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ centreCount m r ∧
      ∀ A : SignedSelection m r, p.IsRoot (selectionValue U A) := by
  obtain ⟨B,b,z⟩ := sliced_equation (thin_path U) (by rwa [thin_one]) r
  refine ⟨initialEquation B,initial_nonzero z,initial_bound _,fun A => ?_⟩
  exact diagonal_root a (by rwa [selected_card]) (selected_iso A)

theorem centre_selection_bound (m r : ℕ) : m.choose r * 2^r ≤ centreCount m r := by
  classical
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨p,n,b,h⟩ := diagonal_values a r
  have i : Function.Injective (selectionValue (r:=r) U) :=
    (different_losses a).comp selected_injective
  have e : Finset.univ.image (selectionValue (r:=r) U) ⊆ p.roots.toFinset := by
    intro v hv
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hv
    exact Multiset.mem_toFinset.mpr ((mem_roots n).mpr (h A))
  have l := ((Finset.card_le_card e).trans (Multiset.toFinset_card_le _)).trans
    ((card_roots' _).trans b)
  rwa [Finset.card_image_of_injective _ i, Finset.card_univ, selection_card] at l

theorem weight_selection_bound (hr : r ≤ m) : 2^m * m.choose r ≤ weight m r := by
  rw [weight_centre]
  apply le_trans _ (Nat.mul_le_mul_left _ (centre_selection_bound m r))
  rw [mul_comm (m.choose r), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr]

theorem collision_selection (m : ℕ) : 6^m - 4^m ≤ collisionCount m := by
  apply Nat.sub_le_iff_le_add.mpr
  have s : (4:ℕ)^m = ∑ i : Fin (m+1), 2^m * m.choose i.val := by
    rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => m.choose i),
      Nat.sum_range_choose,← mul_pow,show (2:ℕ)*2=4 by decide]
  have t : (6:ℕ)^m = ∑ i : Fin (m+1), 2^m * m.choose i.val * 2^(m-i.val) := by
    rw [show 6 = 2*(1+2) by decide, mul_pow, add_pow, Finset.mul_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [one_pow,one_mul,Nat.cast_id]
    ring
  rw [t, collisionCount, s, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := weight_selection_bound (m:=m) (r:=i.val) (by omega)
  rw [weight_centre,mul_comm (2^(m-i.val))] at h
  have e := Nat.mul_le_mul_right (2^(m-i.val)-1) h
  rw [Nat.mul_sub, mul_one] at e
  omega

theorem discriminant_lower (a : AlgebraicIndependent ℚ (flat U))
    (φ : DataField m →+* F) (g : ∀ i, φ (dataVar m i)=rescaled U i.1 i.2) :
    (blowup φ).discr ≠ 0 ∧ ((6^m - 4^m : ℕ):ℚ) ≤ (blowup φ).discr.order := by
  obtain ⟨n,e⟩ := discriminant_order a φ g
  exact ⟨n,by rw [e]; exact_mod_cast collision_selection m⟩

theorem centre_four_lower :
    24 ≤ centreCount 4 2 ∧ 32 ≤ centreCount 4 3 ∧ 16 ≤ centreCount 4 4 :=
  ⟨centre_selection_bound 4 2,centre_selection_bound 4 3,centre_selection_bound 4 4⟩

theorem discriminant_four_lower : 1040 ≤ collisionCount 4 := by
  rw [collision_four]
  obtain ⟨a,b,_⟩ := centre_four_lower
  omega

end SP03.Series
end
