module

public import MF31.FiveBlock
public import MF31.Weights
public import MF31.Quadratic
public import MF31.Median
public import Mathlib.Topology.Instances.Matrix

/-!
# Encoding a single unstable plane on the five-dimensional box

The coordinate change isolates a real invariant two-plane. A triangular
matrix with identity on that plane and an invertible quadratic on the
quotient removes the off-diagonal block on the prescribed boundary.
-/
@[expose] public section
namespace MF31.Box

open Matrix Median
noncomputable section
namespace Reduction

private abbrev J := Fin 2 ⊕ Fin 3
private abbrev E := J → ℝ
private abbrev M := Matrix (Fin 5) (Fin 5) ℝ
private abbrev L := Matrix (Fin 5) J ℝ
private abbrev R := Matrix J (Fin 5) ℝ
private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℝ
private abbrev M₃ := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Off := Matrix (Fin 2) (Fin 3) ℝ

private def raw (A : M) (x : Point) (a b c s : ℝ) : Point :=
  point A x a b c + s • center A x

private theorem raw_ne (A : M) (h : IsP2 A) (x : Point) (hx : x ≠ 0)
    (a b c s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hp : 0 < a+b+c+s) (he : a = 0 ∨ b = 0 ∨ c = 0) : raw A x a b c s ≠ 0 := by
  by_cases hh : a+b+c = 0
  · have hn := cone_ne_zero A h x hx 1 0 0 1 zero_le_one le_rfl le_rfl (by norm_num) (by simp) ⟨zero_le_one,le_rfl⟩
    have hcen : center A x ≠ 0 := by simpa only [cone_one] using hn
    have sa : a = 0 := by linarith
    have sb : b = 0 := by linarith
    have sc : c = 0 := by linarith
    simpa only [raw, point, sa, sb, sc, zero_smul, add_zero, zero_add] using
      smul_ne_zero (show s ≠ 0 by linarith) hcen
  have hh' : 0 < a+b+c := lt_of_le_of_ne (by positivity) (Ne.symm hh)
  have hn := cone_ne_zero A h x hx (a/(a+b+c)) (b/(a+b+c)) (c/(a+b+c))
    (s/(a+b+c+s)) (by positivity) (by positivity) (by positivity)
    (by rw [← add_div, ← add_div, div_self hh]) (by rcases he with h'|h'|h' <;> simp [h'])
    ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩
  intro hr
  apply hn
  rw [← smul_right_inj hp.ne', smul_zero, ← hr]
  funext i
  simp only [cone, raw, point, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

private theorem raw_neg (A : M) (x : Point) (a b c s : ℝ) :
    raw A (-x) a b c s = -raw A x a b c s := by
  have negm (u v w : ℝ) : med (-u) (-v) (-w) = -med u v w := by
    unfold med
    simp only [min_def, max_def]
    grind
  have hm : center A (-x) = -center A x := by
    funext i
    simp only [center, Matrix.mulVec_neg, Pi.neg_apply, negm]
  simp only [raw, point, Matrix.mulVec_neg, hm, smul_neg, neg_add]

private def initial (p : Point) : E :=
  Sum.elim ![height p,0] ![p 0,p 1,p 2]

private def finish (p : Point) : E :=
  Sum.elim ![height p * p 3,height p * p 4] ![p 0,p 1,p 2]

private def reorder (u : E) : Point :=
  ![u (.inr 0), u (.inr 1), u (.inr 2), u (.inl 0), u (.inl 1)]

private theorem initial_ne (p : Point) : initial p ≠ 0 := by
  intro he
  have p₀ : p 0 = 0 := congrFun he (.inr 0)
  have p₁ : p 1 = 0 := congrFun he (.inr 1)
  have p₂ : p 2 = 0 := congrFun he (.inr 2)
  have h₀ : height p = 0 := congrFun he (.inl 0)
  simp [height, p₀, p₁, p₂] at h₀

private theorem reorder_ne (u : E) (hu : u ≠ 0) : reorder u ≠ 0 := by
  intro he
  apply hu
  funext i
  rcases i with i | i
  · fin_cases i
    · exact congrFun he 3
    · exact congrFun he 4
  · fin_cases i
    · exact congrFun he 0
    · exact congrFun he 1
    · exact congrFun he 2

private theorem initial_rev (p : Point) (hp : p ∈ box)
    (hb : ∃ i : Fin 5, i.val < 3 ∧ |p i| = 1) : initial (rev p) = -initial p := by
  have bounds (i : Fin 5) : |p i| ≤ 1 := abs_le.mpr ⟨hp.1 i, hp.2 i⟩
  have hh : height p = 0 := by
    apply sub_eq_zero.mpr
    refine le_antisymm ?_ (max_le (bounds 0) (max_le (bounds 1) (bounds 2)))
    obtain ⟨i,hi,h⟩ := hb
    rw [← h]
    fin_cases i <;> simp_all
  have hef : height (rev p) = 0 := by simpa [height, rev] using hh
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [initial, hh, hef, rev]

private theorem initial_cont : Continuous initial := by
  apply continuous_pi
  intro i
  rcases i with i | i <;> fin_cases i <;> simp [initial, height] <;> fun_prop

private theorem reorder_cont : Continuous reorder := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [reorder] <;> fun_prop

private def tri (D : M₂) (U : Off) (B : M₃) (a b c s : ℝ) : Matrix J J ℝ :=
  fromBlocks (1 : M₂) (b • U + c • (D*U + U*B)) 0
    ((a+s) • (1 : M₃) + b • B + c • (B*B))

private theorem tri_unit (D : M₂) (U : Off) (B : M₃) (hs : Stable B)
    (a b c s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs' : 0 ≤ s)
    (hp : 0 < a+b+c+s) : IsUnit (tri D U B a b c s).det := by
  rw [tri, Matrix.det_fromBlocks_zero₂₁, det_one, one_mul, ← Matrix.isUnit_iff_isUnit_det]
  exact quad_unit B hs _ _ _ (by positivity) hb hc (by linarith)

private theorem tri_cont (D : M₂) (U : Off) (B : M₃) (a b c s : Point → ℝ)
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c) (cs : Continuous s) :
    Continuous (fun p => tri D U B (a p) (b p) (c p) (s p)) := by
  apply continuous_matrix
  intro i j
  rcases i with i|i <;> rcases j with j|j <;> simp only [tri, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul] <;> fun_prop

private def normalize (Q : Matrix J J ℝ) (w : E) := Q.det⁻¹ • (Q.adjugate *ᵥ w)

private theorem normalize_inv (Q : Matrix J J ℝ) (hQ : IsUnit Q.det) (w : E) :
    normalize Q (Q *ᵥ w) = w := by
  rw [normalize, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, inv_smul_smul₀ (isUnit_iff_ne_zero.mp hQ)]

private theorem normalize_ne (Q : Matrix J J ℝ) (hQ : IsUnit Q.det)
    (w : E) (hw : w ≠ 0) : normalize Q w ≠ 0 := by
  intro he
  apply hw
  have h := congrArg (fun x => Q *ᵥ x) he
  dsimp only [normalize] at h
  rwa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, inv_smul_smul₀ (isUnit_iff_ne_zero.mp hQ), Matrix.mulVec_zero] at h

private theorem normalize_cont (Q : Point → Matrix J J ℝ) (w : Point → E)
    (hq : Continuous Q) (hw : Continuous w)
    (hu : ∀ p ∈ box, IsUnit (Q p).det) :
    ContinuousOn (fun p => normalize (Q p) (w p)) box := by
  exact (hq.matrix_det.continuousOn.inv₀ fun p hp => isUnit_iff_ne_zero.mp (hu p hp)).smul
    (hq.matrix_adjugate.matrix_mulVec hw).continuousOn

private theorem raw_cont (A : M) (S : L) (T : R) (a b c s : Point → ℝ)
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c) (cs : Continuous s) :
    Continuous fun p => T *ᵥ raw A (S *ᵥ initial p) (a p) (b p) (c p) (s p) := by
  have hi := (continuous_const (y := S)).matrix_mulVec initial_cont
  have hm : Continuous fun p => center A (S *ᵥ initial p) := by
    have hh : Continuous fun p : Point =>
        cone A (S *ᵥ initial p) 0 0 0 1 :=
      (cone_continuous A).comp (hi.prodMk (continuous_const (y := ((0:ℝ),(0:ℝ),(0:ℝ),(1:ℝ)))))
    simpa only [cone_one] using hh
  refine Continuous.matrix_mulVec continuous_const ?_
  exact ((ca.smul hi |>.add <| cb.smul (continuous_const.matrix_mulVec hi)).add
    (cc.smul (continuous_const.matrix_mulVec hi))).add (cs.smul hm)

private theorem side_calc (A : M) (S : L) (T : R) (D : M₂) (U : Off) (B : M₃)
    (hst : S*T = 1) (hts : T*S = 1) (he : T*A*S = fromBlocks D U 0 B)
    (p : Point) (a b c : ℝ)
    (hc : a • (1 : M₂) + b • D + c • (D*D) = !![p 3, -(p 4); p 4, p 3]) :
    T *ᵥ raw A (S *ᵥ initial p) a b c 0 = tri D U B a b c 0 *ᵥ finish p := by
  let K := fromBlocks D U 0 B
  have e₂ : T*(A*A)*S = K*K := by
    unfold K
    rw [← he, Matrix.mul_assoc (T*A) S, ← Matrix.mul_assoc S,
      ← Matrix.mul_assoc S, hst, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have ha : T *ᵥ raw A (S *ᵥ initial p) a b c 0 =
      (a • (1 : Matrix J J ℝ) + b • K + c • (K*K)) *ᵥ initial p := by
    rw [raw, zero_smul, add_zero, point, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [← Matrix.mul_assoc T] at e₂
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hts, e₂, he,
      Matrix.one_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, K]
  rw [ha]
  have hh : a • (1 : Matrix J J ℝ) + b • K + c • (K*K) =
      fromBlocks !![p 3, -(p 4); p 4, p 3] (b • U + c • (D*U + U*B)) 0
        (a • (1 : M₃) + b • B + c • (B*B)) := by
    rw [← fromBlocks_one (l := Fin 2) (m := Fin 3)]
    simp only [K, fromBlocks_multiply, fromBlocks_smul, fromBlocks_add, smul_zero,
      zero_add, add_zero, Matrix.zero_mul, Matrix.mul_zero, hc]
  rw [hh, tri, add_zero, fromBlocks_mulVec, fromBlocks_mulVec]
  have h₁ : !![p 3, -(p 4); p 4, p 3] *ᵥ (initial p ∘ Sum.inl) = finish p ∘ Sum.inl := by
    funext i
    fin_cases i <;> simp [initial, finish, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [h₁, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec]
  rfl

private theorem from_block (A : M) (h : IsP2 A) (S : L) (T : R) (D : M₂) (U : Off) (B : M₃)
    (hst : S*T = 1) (hts : T*S = 1) (he : T*A*S = fromBlocks D U 0 B) (hs : Stable B)
    (a b c s : Point → ℝ) (ca : Continuous a) (cb : Continuous b)
    (cc : Continuous c) (cs : Continuous s)
    (pos : ∀ p ∈ box, 0 ≤ a p ∧ 0 ≤ b p ∧ 0 ≤ c p ∧ 0 ≤ s p ∧ 0 < a p + b p + c p + s p)
    (edge : ∀ p, a p=0 ∨ b p=0 ∨ c p=0)
    (eq : ∀ p, a p • (1 : M₂) + b p • D + c p • (D*D) = !![p 3, -(p 4); p 4, p 3])
    (side : ∀ p ∈ box, (∃ i : Fin 5, 3 ≤ i.val ∧ |p i|=1) → s p = 0)
    (rev_eq : ∀ p, a (rev p) = a p ∧ b (rev p) = b p ∧ c (rev p) = c p ∧ s (rev p) = s p) :
    ∃ F, Witness F := by
  let Q (p : Point) := tri D U B (a p) (b p) (c p) (s p)
  let w (p : Point) := T *ᵥ raw A (S *ᵥ initial p) (a p) (b p) (c p) (s p)
  have hu (p : Point) (hp : p ∈ box) : IsUnit (Q p).det := by
    obtain ⟨ha,hb,hc,hs',hp'⟩ := pos p hp
    exact tri_unit D U B hs _ _ _ _ ha hb hc hs' hp'
  refine ⟨fun p => reorder (normalize (Q p) (w p)), ?_, ?_, ?_, ?_⟩
  · exact reorder_cont.comp_continuousOn (normalize_cont Q w (tri_cont D U B a b c s ca cb cc cs)
      (raw_cont A S T a b c s ca cb cc cs) hu)
  · intro p hp
    apply reorder_ne
    apply normalize_ne _ (hu p hp)
    have hv : S *ᵥ initial p ≠ 0 := by
      intro hh
      apply initial_ne p
      have hv := congrArg (fun x => T *ᵥ x) hh
      simpa only [Matrix.mulVec_mulVec, hts, Matrix.one_mulVec, Matrix.mulVec_zero] using hv
    intro hw
    obtain ⟨ha,hb,hc,hs',hp'⟩ := pos p hp
    apply raw_ne A h _ hv _ _ _ _ ha hb hc hs' hp' (edge p)
    unfold w at hw
    have hww := congrArg (fun x => S *ᵥ x) hw
    simpa only [Matrix.mulVec_mulVec, hst, Matrix.one_mulVec, Matrix.mulVec_zero] using hww
  · intro p hp hb
    obtain ⟨h₁,h₂,h₃,h₄⟩ := rev_eq p
    have e : w (rev p) = -w p := by
      unfold w
      rw [initial_rev p hp hb, Matrix.mulVec_neg, h₁,h₂,h₃,h₄, raw_neg, Matrix.mulVec_neg]
    have e' : Q (rev p) = Q p := by unfold Q; rw [h₁,h₂,h₃,h₄]
    change reorder (normalize (Q (rev p)) (w (rev p))) = _
    rw [e, e']
    funext i
    fin_cases i <;> simp [normalize, reorder, Matrix.mulVec_neg]
  · intro p hp hb i
    have eqw : w p = Q p *ᵥ finish p := by
      unfold w Q
      rw [side p hp hb]
      exact side_calc A S T D U B hst hts he p _ _ _ (eq p)
    change reorder (normalize (Q p) (w p)) i = _
    rw [eqw, normalize_inv _ (hu p hp)]
    fin_cases i <;> simp [reorder,finish]

end Reduction

/-- A counterexample in order five would furnish a continuous nonzero
map with the symmetry and boundary data of the parity obstruction. -/
theorem witness_of_unstable (A : Matrix (Fin 5) (Fin 5) ℝ) (h : IsP2 A)
    (hs : ¬ Stable A) : ∃ F, Witness F := by
  obtain ⟨x,y,S,T,U,B,hx,hy,hst,hts,hblk,hs'⟩ := Five.block_form A h hs
  obtain ⟨w⟩ := nonempty_weights x y hx hy
  exact Reduction.from_block A h S T _ U B hst hts hblk hs'
    w.a w.b w.c w.s w.ca w.cb w.cc w.cs w.pos w.edge w.eq w.side w.rev_eq

end
end MF31.Box
