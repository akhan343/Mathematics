module

public import MF31.ExtDef
import all MF31.GenReduction

/-!
# Allowing an arbitrary continuous invertible filling on the quotient

For a stable quotient one may simply add a positive scalar shift to
the quadratic. More generally, the reduction needs invertibility on
the cone over the three edges and exact agreement at its base.
-/

@[expose] public section
namespace MF31.Cube
open Matrix Median
noncomputable section

theorem stable_extends {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (h : Stable B) : Extends B := by
  refine ⟨fun a b c s => (a+s) • (1 : Matrix (Fin m) (Fin m) ℝ) + b • B + c • (B*B),
    ?_, ?_, ?_⟩
  · fun_prop
  · intro a b c
    simp only [add_zero]
  · intro a b c s ha hb hc hs hp _
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact quad_unit B h _ _ _ (by positivity) hb hc (by rcases hp with hp|hp <;> linarith)

namespace Extended
open Reduction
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


variable (W : ℝ → ℝ → ℝ → ℝ → Matrix (Fin m) (Fin m) ℝ)

private def tri (D : M₂) (U : Off) (B : M₃) (a b c s : ℝ) : Matrix J J ℝ :=
  fromBlocks (1 : M₂) (b • U + c • (D*U + U*B)) 0 (W a b c s)

private theorem tri_cont (D : M₂) (U : Off) (B : M₃) (a b c s : Pnt → ℝ)
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c) (cs : Continuous s)
    (cw : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    Continuous (fun p => tri W D U B (a p) (b p) (c p) (s p)) := by
  have h : Continuous (fun p => W (a p) (b p) (c p) (s p)) :=
    cw.comp (ca.prodMk (cb.prodMk (cc.prodMk cs)))
  apply continuous_matrix
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · simp [tri,continuous_const]
  · simp only [tri,fromBlocks_apply₁₂,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  · simp [tri,continuous_const]
  · exact (continuous_apply j).comp ((continuous_apply i).comp h)

private theorem side_calc (A : M) (S : L) (T : R) (D : M₂) (U : Off) (B : M₃)
    (hst : S*T = 1) (hts : T*S = 1) (he : T*A*S = fromBlocks D U 0 B)
    (base : ∀ a b c, W a b c 0 = a • (1 : M₃) + b • B + c • (B*B))
    (p : Pnt) (a b c : ℝ)
    (hc : a • (1 : M₂) + b • D + c • (D*D) = !![p j₀, -(p j₁); p j₁, p j₀]) :
    T *ᵥ raw A (S *ᵥ initial p) a b c 0 = tri W D U B a b c 0 *ᵥ finish p := by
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
  rw [hh, tri, base, fromBlocks_mulVec, fromBlocks_mulVec]
  have h₁ : !![p j₀, -(p j₁); p j₁, p j₀] *ᵥ (initial p ∘ Sum.inl) = finish p ∘ Sum.inl := by
    funext i
    fin_cases i <;> simp [initial, finish, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [h₁, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec]
  rfl

private theorem from_block (A : M) (h : IsP2 A) (S : L) (T : R) (D : M₂) (U : Off) (B : M₃)
    (hst : S*T = 1) (hts : T*S = 1) (he : T*A*S = fromBlocks D U 0 B)
    (cw : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2.1 p.2.2.2))
    (base : ∀ a b c, W a b c 0 = a • (1 : M₃) + b • B + c • (B*B))
    (unit : ∀ a b c s, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ s → (0 < a+b+c ∨ 1 ≤ s) →
      a = 0 ∨ b = 0 ∨ c = 0 → IsUnit (W a b c s).det)
    (a b c s : Pnt → ℝ) (ca : Continuous a) (cb : Continuous b)
    (cc : Continuous c) (cs : Continuous s)
    (pos : ∀ p ∈ box, 0 ≤ a p ∧ 0 ≤ b p ∧ 0 ≤ c p ∧ 0 ≤ s p ∧ 0 < a p + b p + c p + s p)
    (edge : ∀ p, a p=0 ∨ b p=0 ∨ c p=0)
    (eq : ∀ p, a p • (1 : M₂) + b p • D + c p • (D*D) = !![p j₀, -(p j₁); p j₁, p j₀])
    (side : ∀ p ∈ box, (∃ i : Fin (m+2), m ≤ i.val ∧ |p i|=1) → s p = 0)
    (apex : ∀ p, a p = 0 → b p = 0 → c p = 0 → s p = 1)
    (rev_eq : ∀ p, a (rev p) = a p ∧ b (rev p) = b p ∧ c (rev p) = c p ∧ s (rev p) = s p) :
    ∃ F : Point m → Point m, Witness F := by
  let Q (p : Pnt) := tri W D U B (a p) (b p) (c p) (s p)
  let w (p : Pnt) := T *ᵥ raw A (S *ᵥ initial p) (a p) (b p) (c p) (s p)
  have hu (p : Pnt) (hp : p ∈ box) : IsUnit (Q p).det := by
    obtain ⟨ha,hb,hc,hs',hp'⟩ := pos p hp
    unfold Q
    rw [tri, Matrix.det_fromBlocks_zero₂₁, det_one, one_mul]
    refine unit _ _ _ _ ha hb hc hs' ?_ (edge p)
    by_cases hpos : 0 < a p + b p + c p
    · exact Or.inl hpos
    · exact Or.inr (apex p (by linarith) (by linarith) (by linarith)).symm.le
  refine ⟨fun p => reorder (normalize (Q p) (w p)), ?_, ?_, ?_, ?_⟩
  · exact reorder_cont.comp_continuousOn (normalize_cont Q w (tri_cont W D U B a b c s ca cb cc cs cw)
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
    rw [Reduction.normalize, Matrix.mulVec_neg, smul_neg, reorder_neg]
    rfl
  · intro p hp hb i
    have eqw : w p = Q p *ᵥ finish p := by
      unfold w Q
      rw [side p hp hb]
      exact side_calc W A S T D U B hst hts he base p _ _ _ (eq p)
    change reorder (normalize (Q p) (w p)) i = _
    rw [eqw, normalize_inv _ (hu p hp)]
    exact reorder_finish p i

end Extended

theorem witness_of_extended {m : ℕ}
    (A : Matrix (Fin (m+2)) (Fin (m+2)) ℝ) (h : IsP2 A)
    (x y : ℝ) (hx : 0 < x) (hy : y ≠ 0)
    (S : Matrix (Fin (m+2)) (Fin 2 ⊕ Fin m) ℝ)
    (T : Matrix (Fin 2 ⊕ Fin m) (Fin (m+2)) ℝ)
    (U : Matrix (Fin 2) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (hst : S*T = 1) (hts : T*S = 1)
    (hblk : T*A*S = fromBlocks !![-x,-y;y,-x] U 0 B) (hs : Extends B) :
    ∃ F : Point m → Point m, Witness F := by
  obtain ⟨w⟩ := nonempty_weights m x y hx hy
  obtain ⟨W,cw,base,unit⟩ := hs
  exact Extended.from_block W A h S T _ U B hst hts hblk cw base unit
    w.a w.b w.c w.s w.ca w.cb w.cc w.cs w.pos w.edge w.eq w.side w.apex w.rev_eq

end
end MF31.Cube
