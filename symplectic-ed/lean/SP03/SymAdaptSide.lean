module
public import SP03.SymAdaptReduced

/-! Reduction of one orientation of the compressed commutator. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix
set_option maxHeartbeats 900000
variable {R K i r : Type} [CommRing R] [Field K] [Fintype i] [DecidableEq i]
  [Fintype r] [DecidableEq r] {ρ : R →+* K} {Z P Q J G : Matrix i i R} {t : R}
  {H E : Matrix r i R} {D : Matrix i i K}

structure Side (ρ : R →+* K) (t : R) (A B U : Matrix r r R) (T X : Matrix r r K) : Prop where
  data : ∃ F : Matrix r r R, ∃ V : Matrix r r K, U*B+B*Uᵀ = t • F ∧
    Action (A.map ρ) T (U.map ρ) X (F.map ρ) V

theorem Pivot.side (h : Pivot Z P Q H E) (reg : ∀ x, ρ x ≠ 0 → IsUnit x)
    (small : ρ t = 0) (ps : Pᵀ = P) (pj : P * J = J * P) (jj : J*J = -1) (jt : Jᵀ = -J)
    (pz : P * Z = Z) (col : Zᵀ * J * Z = (t*t) • (Q * J))
    (dim : (P.map ρ).rank = 2 * Fintype.card r)
    (g : J * (Z * Zᵀ) - Z * Zᵀ * J = t • G)
    {N : Matrix i i K} (gn : G.map ρ = J.map ρ * N)
    (n : N = Z.map ρ * Dᵀ + J.map ρ * D * (Z.map ρ)ᵀ * J.map ρ)
    (s : Nᵀ = N) :
    let L := Z * Eᵀ
    let M := Zᵀ * Hᵀ
    Side ρ t (gram L) (gram M) (H*J*L)
      ((M.map ρ)ᵀ * Dᵀ * L.map ρ) ((M.map ρ)ᵀ * Dᵀ * J.map ρ * L.map ρ) := by
  let L := Z * Eᵀ
  let M := Zᵀ * Hᵀ
  have fac := h.factor reg small ps pj jj pz col dim
  obtain ⟨W,w⟩ := fac
  have fact : Z.map ρ = L.map ρ * (M.map ρ)ᵀ := by
    have e := congrArg (fun X => X.map ρ) w
    rw [map_diff,map_scale,map_mul,small,zero_mul,zero_smul,sub_eq_zero] at e
    rw [e,show M=Zᵀ*Hᵀ from rfl,← Matrix.transpose_map,transpose_mul,transpose_transpose,
      transpose_transpose,Matrix.map_mul]
  obtain ⟨F,f,k⟩ := commutator small jt ⟨W,w⟩ g
  have cv := h.cover small ps pj jj pz col dim
  have pl : P*L=L := by unfold L; rw [← Matrix.mul_assoc,pz]
  have iso : Lᵀ * J * L = (t*t) • (E * (Q * J) * Eᵀ) := by
    unfold L
    rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc E,
      Matrix.mul_assoc E,col,Matrix.mul_smul,Matrix.smul_mul]
  have apply_map {α β : Type} {A B : Matrix α β R} (e : A = B) :
      A.map ρ = B.map ρ := congrArg (fun v => v.map ρ) e
  have a := apply_map jt
  have b := apply_map jj
  have c := apply_map pj
  have d := apply_map pl
  have e := apply_map (show H*L=1 from h.unit')
  have y := apply_map iso
  change (L * H + supplement J L H * (Lᵀ*J)).map ρ = P.map ρ at cv
  simp only [Matrix.map_mul,Matrix.transpose_map,map_id,map_opp,map_sum,supplement,
    map_scale,map_mul,small,zero_mul,zero_smul] at a b c d e y cv
  rw [fact] at n
  have act := action a b c d e y cv n s
  refine ⟨F,(M.map ρ)ᵀ * Dᵀ * J.map ρ * (H.map ρ)ᵀ,f,?_⟩
  change Action ((gram L).map ρ) _ ((H*J*L).map ρ) _ (F.map ρ) _
  rw [k]
  simpa only [L,M,gram,Matrix.map_mul,Matrix.transpose_map,gn] using act

end SP03.SymmetricCut.Place.Adapt
end
