module
public import SP03.SymAdaptJoin

/-! The mixed moment law on a summand of half the ambient rank. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix
set_option maxHeartbeats 1600000
variable {R K i : Type} [CommRing R] [IsDomain R] [Field K] [Fintype i] [DecidableEq i]
  {ρ : R →+* K} {Z P Q J G F : Matrix i i R} {t : R}
  {D N M : Matrix i i K}

theorem block (two : (2:K) ≠ 0) (reg : ∀ x, ρ x ≠ 0 → IsUnit x)
    (small : ρ t = 0) (ne : t ≠ 0) (ps : Pᵀ = P) (qs : Qᵀ = Q)
    (pi : P*P=P) (qi : Q*Q=Q) (pj : P*J=J*P) (qj : Q*J=J*Q)
    (jj : J*J = -1) (jt : Jᵀ = -J)
    (pz : P*Z=Z) (zq : Z*Q=Z)
    (col : Zᵀ * J * Z = (t*t) • (Q*J))
    (row : Z * J * Zᵀ = (t*t) • (P*J))
    (dim : (P.map ρ).rank = 2 * (Z.map ρ).rank)
    (dim' : (Q.map ρ).rank = 2 * (Z.map ρ).rank)
    (g : J * (Z * Zᵀ) - Z * Zᵀ * J = t • G)
    (f : J * (Zᵀ * Z) - Zᵀ * Z * J = t • F)
    (gn : G.map ρ = J.map ρ * N) (fm : F.map ρ = J.map ρ * M)
    (n : N = Z.map ρ * Dᵀ + J.map ρ * D * (Z.map ρ)ᵀ * J.map ρ)
    (m : M = (Z.map ρ)ᵀ * D + J.map ρ * Dᵀ * Z.map ρ * J.map ρ)
    (ns : Nᵀ = N) (ms : Mᵀ = M)
    (cubic : ∃ H, Z*Zᵀ*Z = t • H ∧ H.map ρ = Z.map ρ * Dᵀ * Z.map ρ) :
    (Z.map ρ * Dᵀ).trace = 0 ∧ ∀ l : ℕ,
      (J.map ρ * Z.map ρ * J.map ρ * Dᵀ * (Z.map ρ * Dᵀ)^(2*l+1)).trace = 0 := by
  obtain ⟨H,E,h⟩ := exists_pivot reg pi qi qs pz zq (rfl : (Z.map ρ).rank = _)
  have d : (P.map ρ).rank = 2 * Fintype.card (Fin (Z.map ρ).rank) := by
    rw [Fintype.card_fin,dim]
  have d' : (Q.map ρ).rank = 2 * Fintype.card (Fin (Z.map ρ).rank) := by
    rw [Fintype.card_fin,dim']
  have a := h.side reg small ps pj jj jt pz col d g gn n ns
  have b := h.swap.side (D:=Dᵀ) reg small qs qj jj jt
    (by simpa only [transpose_mul,qs] using congrArg Matrix.transpose zq)
    (by rw [transpose_transpose,row]) d' (by rw [transpose_transpose,f]) fm
    (by rw [Matrix.transpose_map,transpose_transpose,transpose_transpose,m]) ms
  let L := Z * Eᵀ
  let R' := Zᵀ * Hᵀ
  let T := (R'.map ρ)ᵀ * Dᵀ * L.map ρ
  let C := (R'.map ρ)ᵀ * J.map ρ * Dᵀ * L.map ρ
  have jt' : (J.map ρ)ᵀ = -(J.map ρ) := by rw [← Matrix.transpose_map,jt,map_opp]
  have y : Side ρ t (gram R') (gram L) (E*J*R') Tᵀ (-Cᵀ) := by
    dsimp only at b
    rw [transpose_transpose,transpose_transpose] at b
    unfold T C L R'
    simpa only [transpose_mul,transpose_transpose,jt',Matrix.neg_mul,Matrix.mul_neg,
      neg_neg,Matrix.mul_assoc] using b
  have v := h.factor reg small ps pj jj pz col d
  obtain ⟨K',hk,rk⟩ := product small v cubic
  have j := join two small ne (gram_sym L) (gram_sym R') hk rk a y
  obtain ⟨W,w⟩ := v
  have fac : Z.map ρ = L.map ρ * (R'.map ρ)ᵀ := by
    have e := congrArg (fun X => X.map ρ) w
    rw [map_diff,map_scale,map_mul,small,zero_mul,zero_smul,sub_eq_zero] at e
    apply e.trans
    rw [show R'=Zᵀ*Hᵀ from rfl,← Matrix.transpose_map,transpose_mul,transpose_transpose,
      transpose_transpose,Matrix.map_mul]
  exact ⟨(factor_linear D fac).trans j.1,
    fun l => (factor_mixed D (J.map ρ) fac l).trans (j.2 l)⟩

#print axioms block
end SP03.SymmetricCut.Place.Adapt
end
