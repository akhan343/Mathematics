module

public import MF31.GenWeights
public import MF31.Quadratic
public import MF31.Median
public import Mathlib.Topology.Instances.Matrix

/-!
# Encoding a single unstable plane on the box with an arbitrary quotient

The coordinate change isolates a real invariant two-plane. A triangular
matrix with identity on that plane and an invertible quadratic on the
quotient removes the off-diagonal block on the prescribed boundary.
-/
@[expose] public section
namespace MF31.Cube

open Matrix Median
noncomputable section
namespace Reduction

variable {m : ℕ}
local notation "Pnt" => Point m
local notation "J" => Fin 2 ⊕ Fin m
local notation "E" => (Fin 2 ⊕ Fin m) → ℝ
local notation "M" => Matrix (Fin (m+2)) (Fin (m+2)) ℝ
local notation "L" => Matrix (Fin (m+2)) (Fin 2 ⊕ Fin m) ℝ
local notation "R" => Matrix (Fin 2 ⊕ Fin m) (Fin (m+2)) ℝ
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "M₃" => Matrix (Fin m) (Fin m) ℝ
local notation "Off" => Matrix (Fin 2) (Fin m) ℝ
local notation "j₀" => Fin.castSucc (Fin.last m)
local notation "j₁" => Fin.last (m+1)

private def raw (A : M) (x : Pnt) (a b c s : ℝ) : Pnt :=
  point A x a b c + s • center A x

private theorem raw_ne (A : M) (h : IsP2 A) (x : Pnt) (hx : x ≠ 0)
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

private theorem raw_neg (A : M) (x : Pnt) (a b c s : ℝ) :
    raw A (-x) a b c s = -raw A x a b c s := by
  have negm (u v w : ℝ) : med (-u) (-v) (-w) = -med u v w := by
    unfold med
    simp only [min_def, max_def]
    grind
  have hm : center A (-x) = -center A x := by
    funext i
    simp only [center, Matrix.mulVec_neg, Pi.neg_apply, negm]
  simp only [raw, point, Matrix.mulVec_neg, hm, smul_neg, neg_add]

private def initial (p : Pnt) : E :=
  Sum.elim ![height p,0] (p ∘ Fin.castAdd 2)

private def finish (p : Pnt) : E :=
  Sum.elim ![height p * p j₀,height p * p j₁] (p ∘ Fin.castAdd 2)

private def reorder (u : E) : Pnt :=
  Fin.append (u ∘ Sum.inr) (u ∘ Sum.inl)

private theorem initial_ne (p : Pnt) : initial p ≠ 0 := by
  intro he
  have hh : height p = 1 := by
    apply height_eq_one
    intro i hi
    exact congrFun he (.inr ⟨i.val,hi⟩)
  have h₀ : height p = 0 := congrFun he (.inl 0)
  linarith

private theorem reorder_ne (u : E) (hu : u ≠ 0) : reorder u ≠ 0 := by
  intro he
  apply hu
  funext i
  rcases i with i | i
  · simpa only [reorder, Fin.append_right, Function.comp_apply, Pi.zero_apply] using
      congrFun he (Fin.natAdd m i)
  · simpa only [reorder, Fin.append_left, Function.comp_apply, Pi.zero_apply] using
      congrFun he (Fin.castAdd 2 i)

private theorem reorder_neg (u : E) : reorder (-u) = -reorder u := by
  funext i
  induction i using Fin.addCases <;> simp [reorder]

private theorem initial_rev (p : Pnt) (hp : p ∈ box)
    (hb : ∃ i : Fin (m+2), i.val < m ∧ |p i| = 1) : initial (rev p) = -initial p := by
  have hh := height_eq_zero p hp hb
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [initial,height_rev,hh]
  · simp [initial,rev]

private theorem initial_cont : Continuous (initial (m := m)) := by
  apply continuous_pi
  intro i
  rcases i with i | i
  · fin_cases i <;> simp [initial, continuous_height, continuous_const]
  · simp [initial, continuous_apply]

private theorem reorder_cont : Continuous (reorder (m := m)) := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases <;> simp [reorder, continuous_apply]

private theorem reorder_finish (p : Pnt) (i : Fin (m+2)) :
    reorder (finish p) i = if i.val < m then p i else height p * p i := by
  induction i using Fin.addCases with
  | left i => simp [reorder, finish]
  | right i =>
    have hn : ¬ (Fin.natAdd m i).val < m := by simp
    rw [ite_eq_right hn, reorder, Fin.append_right]
    fin_cases i <;> rfl

private def tri (D : M₂) (U : Off) (B : M₃) (a b c s : ℝ) : Matrix J J ℝ :=
  fromBlocks (1 : M₂) (b • U + c • (D*U + U*B)) 0
    ((a+s) • (1 : M₃) + b • B + c • (B*B))

private theorem tri_unit (D : M₂) (U : Off) (B : M₃) (hs : Stable B)
    (a b c s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs' : 0 ≤ s)
    (hp : 0 < a+b+c+s) : IsUnit (tri D U B a b c s).det := by
  rw [tri, Matrix.det_fromBlocks_zero₂₁, det_one, one_mul, ← Matrix.isUnit_iff_isUnit_det]
  exact quad_unit B hs _ _ _ (by positivity) hb hc (by linarith)

private theorem tri_cont (D : M₂) (U : Off) (B : M₃) (a b c s : Pnt → ℝ)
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

private theorem normalize_cont (Q : Pnt → Matrix J J ℝ) (w : Pnt → E)
    (hq : Continuous Q) (hw : Continuous w)
    (hu : ∀ p ∈ box, IsUnit (Q p).det) :
    ContinuousOn (fun p => normalize (Q p) (w p)) box := by
  exact (hq.matrix_det.continuousOn.inv₀ fun p hp => isUnit_iff_ne_zero.mp (hu p hp)).smul
    (hq.matrix_adjugate.matrix_mulVec hw).continuousOn

private theorem raw_cont (A : M) (S : L) (T : R) (a b c s : Pnt → ℝ)
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c) (cs : Continuous s) :
    Continuous fun p => T *ᵥ raw A (S *ᵥ initial p) (a p) (b p) (c p) (s p) := by
  have hi := (continuous_const (y := S)).matrix_mulVec initial_cont
  have hm : Continuous fun p => center A (S *ᵥ initial p) := by
    have hh : Continuous fun p : Pnt =>
        cone A (S *ᵥ initial p) 0 0 0 1 :=
      (cone_continuous A).comp (hi.prodMk (continuous_const (y := ((0:ℝ),(0:ℝ),(0:ℝ),(1:ℝ)))))
    simpa only [cone_one] using hh
  refine Continuous.matrix_mulVec continuous_const ?_
  exact ((ca.smul hi |>.add <| cb.smul (continuous_const.matrix_mulVec hi)).add
    (cc.smul (continuous_const.matrix_mulVec hi))).add (cs.smul hm)

private theorem side_calc (A : M) (S : L) (T : R) (D : M₂) (U : Off) (B : M₃)
    (hst : S*T = 1) (hts : T*S = 1) (he : T*A*S = fromBlocks D U 0 B)
    (p : Pnt) (a b c : ℝ)
    (hc : a • (1 : M₂) + b • D + c • (D*D) = !![p j₀, -(p j₁); p j₁, p j₀]) :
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
      fromBlocks !![p j₀, -(p j₁); p j₁, p j₀] (b • U + c • (D*U + U*B)) 0
        (a • (1 : M₃) + b • B + c • (B*B)) := by
    rw [← fromBlocks_one (l := Fin 2) (m := Fin m)]
    simp only [K, fromBlocks_multiply, fromBlocks_smul, fromBlocks_add, smul_zero,
      zero_add, add_zero, Matrix.zero_mul, Matrix.mul_zero, hc]
  rw [hh, tri, add_zero, fromBlocks_mulVec, fromBlocks_mulVec]
  have h₁ : !![p j₀, -(p j₁); p j₁, p j₀] *ᵥ (initial p ∘ Sum.inl) = finish p ∘ Sum.inl := by
    funext i
    fin_cases i <;> simp [initial, finish, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [h₁, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec]
  rfl

private theorem from_block (A : M) (h : IsP2 A) (S : L) (T : R) (D : M₂) (U : Off) (B : M₃)
    (hst : S*T = 1) (hts : T*S = 1) (he : T*A*S = fromBlocks D U 0 B) (hs : Stable B)
    (a b c s : Pnt → ℝ) (ca : Continuous a) (cb : Continuous b)
    (cc : Continuous c) (cs : Continuous s)
    (pos : ∀ p ∈ box, 0 ≤ a p ∧ 0 ≤ b p ∧ 0 ≤ c p ∧ 0 ≤ s p ∧ 0 < a p + b p + c p + s p)
    (edge : ∀ p, a p=0 ∨ b p=0 ∨ c p=0)
    (eq : ∀ p, a p • (1 : M₂) + b p • D + c p • (D*D) = !![p j₀, -(p j₁); p j₁, p j₀])
    (side : ∀ p ∈ box, (∃ i : Fin (m+2), m ≤ i.val ∧ |p i|=1) → s p = 0)
    (rev_eq : ∀ p, a (rev p) = a p ∧ b (rev p) = b p ∧ c (rev p) = c p ∧ s (rev p) = s p) :
    ∃ F : Point m → Point m, Witness F := by
  let Q (p : Pnt) := tri D U B (a p) (b p) (c p) (s p)
  let w (p : Pnt) := T *ᵥ raw A (S *ᵥ initial p) (a p) (b p) (c p) (s p)
  have hu (p : Pnt) (hp : p ∈ box) : IsUnit (Q p).det := by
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
    rw [normalize, Matrix.mulVec_neg, smul_neg, reorder_neg]
    rfl
  · intro p hp hb i
    have eqw : w p = Q p *ᵥ finish p := by
      unfold w Q
      rw [side p hp hb]
      exact side_calc A S T D U B hst hts he p _ _ _ (eq p)
    change reorder (normalize (Q p) (w p)) i = _
    rw [eqw, normalize_inv _ (hu p hp)]
    exact reorder_finish p i

end Reduction

theorem witness_of_block {m : ℕ}
    (A : Matrix (Fin (m+2)) (Fin (m+2)) ℝ) (h : IsP2 A)
    (x y : ℝ) (hx : 0 < x) (hy : y ≠ 0)
    (S : Matrix (Fin (m+2)) (Fin 2 ⊕ Fin m) ℝ)
    (T : Matrix (Fin 2 ⊕ Fin m) (Fin (m+2)) ℝ)
    (U : Matrix (Fin 2) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (hst : S*T = 1) (hts : T*S = 1)
    (hblk : T*A*S = fromBlocks !![-x,-y;y,-x] U 0 B) (hs : Stable B) :
    ∃ F : Point m → Point m, Witness F := by
  obtain ⟨w⟩ := nonempty_weights m x y hx hy
  exact Reduction.from_block A h S T _ U B hst hts hblk hs
    w.a w.b w.c w.s w.ca w.cb w.cc w.cs w.pos w.edge w.eq w.side w.rev_eq

end
end MF31.Cube
