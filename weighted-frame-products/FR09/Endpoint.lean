module
public import FR09.Family

/-! At the threshold q=N+1 an arbitrary conference of order q+1 supplies the pair. -/
@[expose] public section
noncomputable section
open Matrix
namespace FR09

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {Y : Matrix (Option κ) (Option κ) ℂ} {N : ℕ}

def core (Y : Matrix (Option κ) (Option κ) ℂ) := Y.submatrix some some

def border (Y : Matrix (Option κ) (Option κ) ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun i j => Y (some i) none * Y none (some j)

theorem Conference.core_sq (h : Conference Y) :
    core Y * core Y = (Fintype.card κ : ℂ) • (1 : Matrix κ κ ℂ) - border Y := by
  ext i j
  have e := congrArg (fun Z : Matrix (Option κ) (Option κ) ℂ => Z (some i) (some j)) h.square
  simp [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply] at e
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply,
    border, Matrix.of_apply, core, submatrix_apply]
  exact eq_sub_iff_add_eq'.mpr (by simpa using e)

theorem Conference.core_border (h : Conference Y) : core Y * border Y = 0 := by
  ext i j
  have e := congrArg (fun Z : Matrix (Option κ) (Option κ) ℂ => Z (some i) none) h.square
  simp [Matrix.mul_apply, Fintype.sum_option, h.diag] at e
  simp only [core, border, Matrix.mul_apply, submatrix_apply, Matrix.of_apply,
    ← mul_assoc, ← Finset.sum_mul, e, zero_mul, Matrix.zero_apply]

theorem Conference.border_sq (h : Conference Y) :
    border Y * border Y = (Fintype.card κ : ℂ) • border Y := by
  have he := (eq_sub_iff_add_eq'.mp h.core_sq)
  have hb : border Y = (Fintype.card κ : ℂ) • (1 : Matrix κ κ ℂ) - core Y * core Y :=
    eq_sub_iff_add_eq.mpr he
  conv_lhs => lhs; rw [hb]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, h.core_border,
    Matrix.mul_zero, sub_zero]

theorem Conference.endpoint_pair (h : Conference Y) (hq : Fintype.card κ = N+1) :
    PhasePair (core Y) (border Y - 1) N := by
  have hh : (core Y)ᴴ = core Y := by rw [core, conjTranspose_submatrix, h.herm]
  have hb : (border Y)ᴴ = border Y := by
    have e := h.core_sq
    have he : border Y = (Fintype.card κ : ℂ) • (1 : Matrix κ κ ℂ) - core Y * core Y :=
      eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq'.mp e)
    rw [he]
    simp [hh]
  have hc : border Y * core Y = 0 := by
    simpa [hh,hb] using congrArg Matrix.conjTranspose h.core_border
  refine ⟨hh, by rw [conjTranspose_sub, hb, conjTranspose_one], fun i => h.diag (some i),
    ?_, fun i j hij => h.flat _ _ (mt Option.some.inj hij), ?_, ?_, ?_⟩
  · intro i
    have he : Y none (some i) = star (Y (some i) none) := by
      rw [← conjTranspose_apply, h.herm]
    simp [border, he, Complex.mul_conj',h.flat (some i) none (by simp)]
  · intro i j hij
    simp [border,hij,h.flat (some i) none (by simp),h.flat none (some j) (by simp)]
  · rw [Matrix.mul_sub, Matrix.sub_mul, hc, h.core_border, Matrix.one_mul, Matrix.mul_one]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h.border_sq,
      h.core_sq, hq, Nat.cast_add, Nat.cast_one]
    module

theorem endpoint {ι : Type*} [Fintype ι] [DecidableEq ι] {X M : Matrix ι ι ℂ}
    {m : ℕ} (hm : 2 ≤ m) (hc : Fintype.card ι = 2*m)
    (hX : Conference X) (hr : Reverses X M) (hy : ExistsETF (m+1)) :
    ExistsETF (m*(2*m+1)) := by
  obtain ⟨Z,hZ⟩ := (existsETF_iff (d := m+1) (by omega)).mp hy
  have hc' : Fintype.card (Option (Fin (2*m+1))) = 2*(m+1) := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  have hp := (hZ.relabel (Fintype.equivFinOfCardEq hc')).endpoint_pair
    (N := Fintype.card ι) (by rw [Fintype.card_fin, hc])
  apply (product_conference hX hr hp).existsETF (by exact Nat.mul_pos (by omega) (by omega))
  rw [Fintype.card_prod, hc, Fintype.card_fin, Nat.mul_assoc]

theorem endpoint_etf {m : ℕ} (hm : 2 ≤ m) (hp : IsPrimePow (2*m-1))
    (hy : ExistsETF (m+1)) : ExistsETF (m*(2*m+1)) := by
  obtain ⟨ι,f,t,X,M,hc,hX,hM⟩ := paley_seed hm hp
  exact endpoint hm hc hX hM hy

theorem etf105 : ExistsETF 105 :=
  endpoint_etf (m := 7) (by decide) (show Nat.Prime 13 by decide).isPrimePow
    (paley_etf (m := 4) (by decide) (show Nat.Prime 7 by decide).isPrimePow
      |>.double (by decide))

end FR09
