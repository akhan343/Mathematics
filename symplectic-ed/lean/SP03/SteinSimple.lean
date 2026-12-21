module
public import SP03.SteinSlopes

/-! Simplicity and the ordinary quotient dimension, with no radical operation. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

variable {b c d Y : Sq m}
theorem matrix_slope (δ : Derivation ℚ ℂ ℂ) (u : b.map δ=0) (v : c.map δ=0)
    (e : num b c Y=den Y^2 • d) (i j : Fin m) :
    HasDerivAt (fun t : ℂ => num b c (Y+t • Y.map δ) i j - den (Y+t • Y.map δ)^2*d i j)
      (den Y^2 * δ (d i j)) 0 := by
  have g := num_slope δ b c Y i j
  simp only [u,v,smul_zero,add_zero,e,Matrix.smul_apply,smul_eq_mul] at g
  have k := g.fun_sub (((den_slope δ Y).fun_pow 2).mul_const (d i j))
  simp only [zero_smul,add_zero,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
    two_smul,Nat.cast_ofNat] at k
  convert k using 1
  ring

theorem scalar_slope (δ : Derivation ℚ ℂ ℂ) (h : den Y≠0) (u v : ℂ) :
    HasDerivAt (fun t : ℂ => (u+t*((v-u*δ (den Y))/den Y))*den (Y+t • Y.map δ)-1) v 0 := by
  have k := (((hasDerivAt_id' (0:ℂ)).mul_const ((v-u*δ (den Y))/den Y)).const_add u).fun_mul
    (den_slope δ Y)
  simpa only [zero_smul,add_zero,zero_mul,one_mul,div_mul_cancel₀ _ h,sub_add_cancel] using
    k.sub_const 1

theorem regular (a : Independent b c d) (x : Slot m → ℂ) (p : polys (rows b c d) x=0) :
    RegularAt (polys (rows b c d)) x := by
  obtain ⟨A,_,h⟩ := auxiliary a
  obtain ⟨⟨o,w⟩,_⟩ := vanishing.mp p
  have n := den_ne.mpr o
  have e := (num_spec o b c).trans (congrArg (den (read x)^2 • ·) w)
  intro y
  obtain ⟨δ,_,u,v,k⟩ := h 0 0 0 ((den (read x)^2)⁻¹ • read y)
  let z := write ((y none-x none*δ (den (read x)))/den (read x)) ((read x).map δ)
  refine ⟨z,hasDerivAt_pi.mpr ?_⟩
  rintro (_|⟨i,j⟩) <;> simp_rw [polys_rows]
  · exact scalar_slope δ n (x none) (y none)
  · have t := matrix_slope δ u v e i j
    have q : δ (d i j)=(den (read x)^2)⁻¹*y (some (i,j)) := congrArg (fun M => M i j) k
    rw [q,mul_inv_cancel_left₀ (pow_ne_zero 2 n)] at t
    exact t

theorem product (a : Independent b c d) :
    Nonempty (CoordinateRing (rows b c d) ≃ₐ[ℂ] (Fin (edDegree m) → ℂ)) := by
  obtain ⟨e⟩ := zeros_count a
  exact product_algebra _ (regular a) e

theorem dimension (a : Independent b c d) :
    Module.finrank ℂ (CoordinateRing (rows b c d))=edDegree m := by
  obtain ⟨e⟩ := product a
  rw [e.toLinearEquiv.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

end SP03.Stein
