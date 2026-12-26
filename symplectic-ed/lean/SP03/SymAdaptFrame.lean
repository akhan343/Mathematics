module
public import SP03.SymAdaptRank

/-! A maximal minor over the residue field gives a factorization modulo t². -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix
set_option maxHeartbeats 650000
variable {R K i j r : Type} [CommRing R] [Field K] [Fintype i] [DecidableEq i]
  [Fintype r] [DecidableEq r] {ρ : R →+* K} {Z P Q J : Matrix i i R} {t : R}

omit [Fintype i] in
theorem map_id (ρ : R →+* K) : (1 : Matrix i i R).map ρ = 1 :=
  Matrix.map_one _ (map_zero ρ) (map_one ρ)

omit [Fintype i] [DecidableEq i] in
theorem map_sum (ρ : R →+* K) (A B : Matrix i j R) :
    (A+B).map ρ = A.map ρ + B.map ρ := by ext; simp

omit [Fintype i] [DecidableEq i] in
theorem map_diff (ρ : R →+* K) (A B : Matrix i j R) :
    (A-B).map ρ = A.map ρ - B.map ρ := by ext; simp

omit [Fintype i] [DecidableEq i] in
theorem map_opp (ρ : R →+* K) (A : Matrix i j R) :
    (-A).map ρ = -(A.map ρ) := by ext; simp

omit [Fintype i] [DecidableEq i] in
theorem map_scale (f : R →+* K) (x : R) (B : Matrix i j R) :
    (x • B).map f = f x • B.map f := by
  ext a b
  simp [smul_eq_mul]

def pick (f : r → i) (R : Type) [CommRing R] : Matrix i r R :=
  of fun a b => if a = f b then 1 else 0

omit [Fintype r] [DecidableEq r] in
theorem pick_corner (M : Matrix i i R) (f g : r → i) :
    (pick f R)ᵀ * M * pick g R = M.submatrix f g := by
  ext a b
  simp [pick,Matrix.mul_apply]

/-- Left and right selectors are supported on the projected summands. -/
structure Pivot (Z P Q : Matrix i i R) (H E : Matrix r i R) : Prop where
  hp : H * P = H
  eq : E * Q = E
  unit : H * Z * Eᵀ = 1

theorem exists_pivot (reg : ∀ x, ρ x ≠ 0 → IsUnit x)
    (pi : P * P = P) (qi : Q * Q = Q) (qs : Qᵀ = Q)
    (pz : P * Z = Z) (zq : Z * Q = Z) {n : ℕ} (rank : (Z.map ρ).rank = n) :
    ∃ H E : Matrix (Fin n) i R, Pivot Z P Q H E := by
  obtain ⟨f,g,d⟩ := le_rank_iff_exists_det_submatrix_ne_zero.mp rank.ge
  let M := Z.submatrix f g
  have inv : IsUnit M.det := reg _ (by rw [RingHom.map_det]; exact d)
  refine ⟨M⁻¹ * (pick f R)ᵀ * P, (pick g R)ᵀ * Q, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc,pi]
  · rw [Matrix.mul_assoc,qi]
  · rw [transpose_mul,transpose_transpose,qs,Matrix.mul_assoc _ P,pz,← Matrix.mul_assoc,
      Matrix.mul_assoc _ Z,zq,Matrix.mul_assoc M⁻¹,Matrix.mul_assoc M⁻¹,
      pick_corner]
    exact nonsing_inv_mul M inv

variable {H E : Matrix r i R}

omit [DecidableEq i] [Fintype r] in
theorem Pivot.swap (h : Pivot Z P Q H E) : Pivot Zᵀ Q P E H := by
  refine ⟨h.eq,h.hp,?_⟩
  simpa only [transpose_mul,transpose_transpose,transpose_one,Matrix.mul_assoc]
    using congrArg Matrix.transpose h.unit

omit [DecidableEq i] [Fintype r] in
theorem Pivot.unit' (h : Pivot Z P Q H E) : H * (Z * Eᵀ) = 1 := by
  rw [← Matrix.mul_assoc,h.unit]

theorem Pivot.cover (h : Pivot Z P Q H E) (small : ρ t = 0)
    (ps : Pᵀ = P) (pj : P * J = J * P) (jj : J * J = -1)
    (pz : P * Z = Z) (col : Zᵀ * J * Z = (t*t) • (Q * J))
    (dim : (P.map ρ).rank = 2 * Fintype.card r) :
    let L := Z * Eᵀ
    let C := supplement J L H
    (L * H + C * (Lᵀ * J)).map ρ = P.map ρ := by
  have pl : P * (Z * Eᵀ) = Z * Eᵀ := by rw [← Matrix.mul_assoc,pz]
  have iso : (Z * Eᵀ)ᵀ * J * (Z * Eᵀ) = (t*t) • (E * (Q * J) * Eᵀ) := by
    rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc E,
      Matrix.mul_assoc E,col,Matrix.mul_smul,Matrix.smul_mul]
  have apply_map {α β : Type} {A B : Matrix α β R} (e : A = B) :
      A.map ρ = B.map ρ := congrArg (fun v => v.map ρ) e
  have a := apply_map ps
  have b := apply_map pj
  have c := apply_map jj
  have d := apply_map pl
  have e := apply_map h.hp
  have f := apply_map h.unit'
  have g := apply_map iso
  simp only [Matrix.map_mul,map_id,map_opp,Matrix.transpose_map,
    map_scale,map_mul,small,zero_mul,zero_smul] at a b c d e f g
  dsimp only
  simp only [supplement,Matrix.map_mul,map_sum,map_opp,Matrix.transpose_map]
  exact lagrangian a b c d e f g dim

theorem Pivot.factor (h : Pivot Z P Q H E) (reg : ∀ x, ρ x ≠ 0 → IsUnit x)
    (small : ρ t = 0) (ps : Pᵀ = P) (pj : P * J = J * P) (jj : J * J = -1)
    (pz : P * Z = Z) (col : Zᵀ * J * Z = (t*t) • (Q * J))
    (dim : (P.map ρ).rank = 2 * Fintype.card r) :
    ∃ W, Z - (Z * Eᵀ) * (H * Z) = (t*t) • W := by
  let L := Z * Eᵀ
  let C := supplement J L H
  let G := 1 - P + (L * H + C * (Lᵀ * J))
  have g : G.map ρ = 1 := by
    have s := h.cover small ps pj jj pz col dim
    change (L * H + C * (Lᵀ * J)).map ρ = P.map ρ at s
    unfold G
    rw [map_sum,s,map_diff,map_id,sub_add_cancel]
  have inv : IsUnit G.det := reg _ (by rw [RingHom.map_det,RingHom.mapMatrix_apply,g,det_one]; exact one_ne_zero)
  let W := Z - L * (H * Z)
  have pw : P * W = W := by
    have pl : P * L = L := by unfold L; rw [← Matrix.mul_assoc,pz]
    unfold W
    rw [Matrix.mul_sub,pz,← Matrix.mul_assoc P L,pl]
  have hw : H * W = 0 := by
    unfold W L
    rw [Matrix.mul_sub,← Matrix.mul_assoc H (Z * Eᵀ),h.unit',Matrix.one_mul,sub_self]
  have jw : Lᵀ * J * W = (t*t) • (E * (Q * J) * (1 - Eᵀ * (H * Z))) := by
    have w : W = Z * (1 - Eᵀ * (H * Z)) := by
      unfold W L
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc]
    rw [w,show L=Z*Eᵀ from rfl,transpose_mul,transpose_transpose,← Matrix.mul_assoc,
      Matrix.mul_assoc E,Matrix.mul_assoc E,col,Matrix.mul_smul,
      Matrix.smul_mul]
  have v : G * W = (t*t) • (C * (E * (Q * J) * (1 - Eᵀ * (H * Z)))) := by
    unfold G
    rw [Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,pw,sub_self,zero_add,Matrix.add_mul,
      Matrix.mul_assoc,hw,Matrix.mul_zero,zero_add,Matrix.mul_assoc,jw,Matrix.mul_smul]
  refine ⟨G⁻¹ * (C * (E * (Q * J) * (1 - Eᵀ * (H * Z)))),?_⟩
  change W = _
  rw [← Matrix.mul_smul,← v,← Matrix.mul_assoc,nonsing_inv_mul _ inv,Matrix.one_mul]

end SP03.SymmetricCut.Place.Adapt
end
