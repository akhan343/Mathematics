module

public import MF31.PairPeel
import all MF31.PairPeel
import all MF31.GenBlock
import all MF31.Extended
import all MF31.GenReduction
import all MF31.Median
import all MF31.Deletion
import all MF31.Spectral

/-!
# A rank-one correction of the square

The parity obstruction only tests input vectors lying in a hyperplane.
Rotate the leading two-plane and shear the quotient into the kernel
of the correction. The quotient and leading block remain unchanged.
-/
@[expose] public section
namespace MF31.Cube
open Matrix Median Polynomial Spectral Deletion Filter Topology
noncomputable section

namespace Correction

variable {m n : ℕ}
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

private theorem transverse (A : M) (u v : Pnt) (h : IsP (A*A + vecMulVec u v))
    (S : L) (T : R) (hts : T*S = 1) :
    ∃ w : Pnt, IsP (A*A + vecMulVec u w) ∧ (w ᵥ* S) (.inl 1) ≠ 0 := by
  by_cases he : (v ᵥ* S) (.inl 1) = 0
  · let a : Pnt := T (.inl 1)
    let F (t : ℝ) := A*A + vecMulVec u (v + t • a)
    have hc : Continuous F := by
      apply continuous_matrix
      intro i j
      simp only [F, Matrix.add_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have hn : ∀ᶠ t in 𝓝 (0:ℝ), IsP (F t) := by
      unfold IsP
      apply eventually_all.mpr
      intro s
      by_cases hs : s.Nonempty
      · have h0 : 0 < (F 0).principalMinor s := by simpa [F] using h s hs
        have co : Continuous (fun t => (F t).principalMinor s) := by
          simp_rw [principalMinor_def]
          exact (hc.matrix_submatrix (Subtype.val : s → Fin (m+2)) Subtype.val).matrix_det
        exact ((co.tendsto 0).eventually (eventually_gt_nhds h0)).mono fun _ hh _ => hh
      · exact Eventually.of_forall fun _ h' => False.elim (hs h')
    obtain ⟨t,ht,hp⟩ := ((hn.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
      self_mem_nhdsWithin).exists
    have ha : (a ᵥ* S) (.inl 1) = 1 := by
      change (T*S) (.inl 1) (.inl 1) = 1
      rw [hts, Matrix.one_apply_eq]
    refine ⟨v+t • a,ht,?_⟩
    simpa [add_vecMul, smul_vecMul, he, ha] using (show 0 < t from hp).ne'
  · exact ⟨v,h,he⟩

private theorem adjust (A : M) (u v : Pnt) (h : IsP (A*A + vecMulVec u v))
    (x y : ℝ) (S : L) (T : R) (U : Off) (B : M₃)
    (hst : S*T = 1) (hts : T*S = 1)
    (he : T*A*S = fromBlocks !![-x,-y;y,-x] U 0 B) :
    ∃ (S' : L) (T' : R) (U' : Off),
      S'*T' = 1 ∧ T'*S' = 1 ∧ T'*A*S' = fromBlocks !![-x,-y;y,-x] U' 0 B ∧
      ∀ z : E, z (.inl 1) = 0 → S' *ᵥ z ≠ 0 →
        ∃ i, 0 < (S' *ᵥ z) i * ((A*A) *ᵥ (S' *ᵥ z)) i := by
  obtain ⟨w,hw,hd⟩ := transverse A u v h S T hts
  let r := w ᵥ* S
  let d := r (.inl 1)
  change d ≠ 0 at hd
  let q := -r (.inl 0) / d
  let C : M₂ := !![1,-q;q,1]
  let K : Off := Matrix.of fun i j => if i = 0 then 0 else -r (.inr j) / d
  let P := fromBlocks C K 0 (1 : M₃)
  let N := fromBlocks C⁻¹ (-(C⁻¹*K)) 0 (1 : M₃)
  let D : M₂ := !![-x,-y;y,-x]
  have hC : IsUnit C.det := by
    have hdet : C.det = 1 + q^2 := by simp [C,det_fin_two]; ring
    rw [hdet,isUnit_iff_ne_zero]
    positivity
  have hcomm : D*C = C*D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,C,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hPN : P*N = 1 := by
    simp only [P,N,fromBlocks_multiply,Matrix.mul_neg,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv C hC,Matrix.mul_zero,Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, neg_zero,zero_add,neg_add_cancel,fromBlocks_one]
  have hNP : N*P = 1 := by
    simp only [P,N,fromBlocks_multiply,Matrix.nonsing_inv_mul C hC, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add,add_neg_cancel,
      fromBlocks_one]
  have hK : N * fromBlocks D U 0 B * P =
      fromBlocks D ((C⁻¹*D)*K + (C⁻¹*U + -(C⁻¹*K)*B)) 0 B := by
    have eq : C⁻¹ * D * C = D := by
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul C hC,
        Matrix.one_mul]
    simp only [N,P,fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, eq]
  refine ⟨S*P,N*T,(C⁻¹*D)*K + (C⁻¹*U + -(C⁻¹*K)*B),?_,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc S,hPN,Matrix.mul_one,hst]
  · rw [Matrix.mul_assoc, ←Matrix.mul_assoc T, hts,Matrix.one_mul,hNP]
  · rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A,
        ← Matrix.mul_assoc T,← Matrix.mul_assoc T,he,← Matrix.mul_assoc]
    exact hK
  intro z hz hn
  obtain ⟨i,hi⟩ := hw.sign _ hn
  have hg : (r ᵥ* P) (.inl 0) = 0 := by
    simp [P,C,vecMul_apply,dotProduct,Fin.sum_univ_two,q]
    change r (.inl 0) + d * (-r (.inl 0) / d) = 0
    field_simp
    ring
  have hh (j : Fin m) : (r ᵥ* P) (.inr j) = 0 := by
    simp [P,K,Matrix.one_apply,vecMul_apply,dotProduct,Fin.sum_univ_two]
    change d * (-r (.inr j) / d) + r (.inr j) = 0
    field_simp
    ring
  have hv : w ⬝ᵥ ((S*P) *ᵥ z) = 0 := by
    rw [dotProduct_mulVec, ← vecMul_vecMul]
    change (r ᵥ* P) ⬝ᵥ z = 0
    simp [dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,hg,hh,hz]
  refine ⟨i,?_⟩
  rw [Matrix.add_mulVec, vecMulVec_mulVec, hv, MulOpposite.op_zero, zero_smul, add_zero] at hi
  exact hi

-- Start local test. These are the edge and box tests with the
-- square-sign hypothesis restricted to the evaluated input.
open Reduction
private theorem test_cone (A : M) (h : IsP A) (x : Pnt) (hx : x ≠ 0)
    (hx2 : ∃ i, 0 < x i * ((A*A) *ᵥ x) i)
    (a b c t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1)
    (edge : a = 0 ∨ b = 0 ∨ c = 0) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    cone A x a b c t ≠ 0 := by
  intro he
  have eq (i : Fin (m+2)) := congrFun he i
  simp only [cone, point, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, center] at eq
  rcases edge with rfl | rfl | rfl
  · have hn : A *ᵥ x ≠ 0 := by
      obtain ⟨i,hi⟩ := h.sign x hx
      intro hz
      simp [hz] at hi
    obtain ⟨i,hi⟩ := h.sign _ hn
    rw [Matrix.mulVec_mulVec] at hi
    have m (u v w : ℝ) : med u v w = med v w u := by
      unfold med
      rw [min_comm v u, min_comm w u]
      simp only [max_assoc, max_comm]
    apply edge_ne (w := x i) hb hc (by linarith) ht hi
    simpa only [zero_mul, zero_add, m (x i)] using eq i
  · obtain ⟨i,hi⟩ := hx2
    have m (u v w : ℝ) : med u v w = med u w v := by
      unfold med
      rw [min_comm w v]
      exact max_left_comm _ _ _
    apply edge_ne (w := (A *ᵥ x) i) ha hc (by linarith) ht hi
    specialize eq i
    rw [m] at eq
    simpa only [zero_mul, add_zero] using eq
  · obtain ⟨i,hi⟩ := h.sign x hx
    apply edge_ne (w := ((A*A) *ᵥ x) i) ha hb (by linarith) ht hi
    simpa only [zero_mul, add_zero] using eq i

private theorem test_raw (A : M) (h : IsP A) (x : Pnt) (hx : x ≠ 0)
    (hx2 : ∃ i, 0 < x i * ((A*A) *ᵥ x) i)
    (a b c s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hp : 0 < a+b+c+s) (he : a = 0 ∨ b = 0 ∨ c = 0) : raw A x a b c s ≠ 0 := by
  by_cases hh : a+b+c = 0
  · have hn := test_cone A h x hx hx2 1 0 0 1 zero_le_one le_rfl le_rfl (by norm_num) (by simp) ⟨zero_le_one,le_rfl⟩
    have hcen : center A x ≠ 0 := by simpa only [cone_one] using hn
    have sa : a = 0 := by linarith
    have sb : b = 0 := by linarith
    have sc : c = 0 := by linarith
    simpa only [raw, point, sa, sb, sc, zero_smul, add_zero, zero_add] using
      smul_ne_zero (show s ≠ 0 by linarith) hcen
  have hh' : 0 < a+b+c := lt_of_le_of_ne (by positivity) (Ne.symm hh)
  have hn := test_cone A h x hx hx2 (a/(a+b+c)) (b/(a+b+c)) (c/(a+b+c))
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

open Extended
variable (W : ℝ → ℝ → ℝ → ℝ → Matrix (Fin m) (Fin m) ℝ)

private theorem test_box (A : M) (h : IsP A) (S : L) (T : R) (D : M₂) (U : Off) (B : M₃)
    (hgood : ∀ z : E, z (.inl 1) = 0 → S *ᵥ z ≠ 0 →
      ∃ i, 0 < (S *ᵥ z) i * ((A*A) *ᵥ (S *ᵥ z)) i)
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
  let Q (p : Pnt) := Extended.tri W D U B (a p) (b p) (c p) (s p)
  let w (p : Pnt) := T *ᵥ raw A (S *ᵥ initial p) (a p) (b p) (c p) (s p)
  have hu (p : Pnt) (hp : p ∈ box) : IsUnit (Q p).det := by
    obtain ⟨ha,hb,hc,hs',hp'⟩ := pos p hp
    unfold Q
    rw [Extended.tri, Matrix.det_fromBlocks_zero₂₁, det_one, one_mul]
    refine unit _ _ _ _ ha hb hc hs' ?_ (edge p)
    by_cases hpos : 0 < a p + b p + c p
    · exact Or.inl hpos
    · exact Or.inr (apex p (by linarith) (by linarith) (by linarith)).symm.le
  refine ⟨fun p => reorder (normalize (Q p) (w p)), ?_, ?_, ?_, ?_⟩
  · exact reorder_cont.comp_continuousOn (normalize_cont Q w (Extended.tri_cont W D U B a b c s ca cb cc cs cw)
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
    apply test_raw A h _ hv (hgood _ rfl hv) _ _ _ _ ha hb hc hs' hp' (edge p)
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
      exact Extended.side_calc W A S T D U B hst hts he base p _ _ _ (eq p)
    change reorder (normalize (Q p) (w p)) i = _
    rw [eqw, normalize_inv _ (hu p hp)]
    exact reorder_finish p i

private theorem no_imaginary (A : M) (u v : Pnt) (h : IsP (A*A + vecMulVec u v))
    (y : ℝ) (hy : y ≠ 0) (hz : aeval ((0:ℂ) + Complex.I*y) (-A).charpoly = 0) :
    False := by
  obtain ⟨S,T,U,B,hst,hts,he⟩ := Block.blocks A 0 y hy hz
  obtain ⟨S,T,U,hst,hts,he,hgood⟩ := adjust A u v h 0 y S T U B hst hts he
  let D : M₂ := !![-(0:ℝ),-y;y,-(0:ℝ)]
  let z : E := Sum.elim ![1,0] 0
  have hn : S *ᵥ z ≠ 0 := by
    intro hh
    have hh' := congrArg (fun x => T *ᵥ x) hh
    simp only [Matrix.mulVec_mulVec, hts, Matrix.one_mulVec, Matrix.mulVec_zero] at hh'
    exact one_ne_zero (congrFun hh' (.inl 0))
  obtain ⟨i,hi⟩ := hgood z rfl hn
  have hd : D*D = (-(y^2)) • (1:M₂) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hsq : T * (A*A) * S = fromBlocks (D*D) (D*U+U*B) 0 (B*B) := by
    have e : T*(A*A)*S = (T*A*S)*(T*A*S) := by
      rw [Matrix.mul_assoc (T*A) S, ← Matrix.mul_assoc S, ← Matrix.mul_assoc S, hst, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    rw [e, he]
    simp [fromBlocks_multiply,D]
  have hz' : (T * (A*A) * S) *ᵥ z = (-(y^2)) • z := by
    rw [hsq,hd,fromBlocks_mulVec]
    have hr : z ∘ Sum.inr = 0 := rfl
    simp only [hr,Matrix.mulVec_zero, Matrix.zero_mulVec,add_zero,Matrix.smul_mulVec,
      Matrix.one_mulVec]
    funext i
    rcases i with i|i
    · rfl
    · simp [z]
  have he' := congrArg (fun t => S *ᵥ t) hz'
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hst, Matrix.one_mul, Matrix.mulVec_smul] at he'
  rw [Matrix.mulVec_mulVec, he', Pi.smul_apply, smul_eq_mul] at hi
  nlinarith [sq_nonneg (y * (S *ᵥ z) i)]

private theorem regular (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (h : IsP A) (h' : IsP (A*A + vecMulVec u v)) : Regular A := by
  intro z hx hz
  have hy : z.im ≠ 0 := by
    intro hy
    rw [eval_shift] at hz
    obtain hx | hx := hx.eq_or_lt
    · have hz' : z = 0 := Complex.ext hx.symm hy
      rw [hz'] at hz
      have hp := shift_zero h
      rw [hz, Complex.zero_re] at hp
      exact (lt_irrefl _) hp
    have hz' : shift A z = Complex.ofRealHom.mapMatrix (z.re • 1 + A) := by
      rw [shift,map_add]
      congr 1
      ext i j
      by_cases hij : i = j
      · simp [hij,RingHom.mapMatrix_apply]
        exact Complex.ext rfl hy
      · simp [hij,RingHom.mapMatrix_apply]
    rw [hz', ← RingHom.map_det] at hz
    exact (shift_pos h _ hx).ne' ((map_eq_zero_iff Complex.ofRealHom
      Complex.ofReal_injective).mp hz)
  refine ⟨lt_of_le_of_ne hx ?_,hy⟩
  intro he
  match n with
  | 0 => simp at hz
  | 1 =>
    rw [eval_shift,shift,Matrix.det_unique] at hz
    exact hy (by simpa [RingHom.mapMatrix_apply] using congrArg Complex.im hz)
  | m+2 =>
    apply no_imaginary A u v h' z.im hy
    simpa [← he, mul_comm Complex.I] using (show aeval ((z.re:ℂ)+Complex.I*z.im) (-A).charpoly = 0 by
      rw [mul_comm Complex.I,Complex.re_add_im,hz])

end Correction

/-- A P-matrix whose ordinary square has a rank-one P correction has an
even number of unstable conjugate pairs, counted with multiplicity. -/
theorem four_dvd_badCount_correction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) (h : IsP A) (h' : IsP (A*A + vecMulVec u v)) :
    4 ∣ badCount A := by
  have hr := Correction.regular A u v h h'
  have hh := even_count A hr
  by_contra h₀
  have hn := badCount_le A
  match n with
  | 0 | 1 => omega
  | m+2 =>
    obtain ⟨x,y,S,T,U,B,hx,hy,hst,hts,he,hb,h₁⟩ := peel A hr (by omega)
    have h₂ : 4 ∣ badCount B := by omega
    obtain ⟨k,hk⟩ := h₂
    obtain ⟨W,cw,base,unit⟩ := extends_four B hb k hk
    obtain ⟨S,T,U,hst,hts,he,hg⟩ := Correction.adjust A u v h' x y S T U B hst hts he
    obtain ⟨w⟩ := nonempty_weights m x y hx hy
    obtain ⟨F,hF⟩ := Correction.test_box W A h S T _ U B hg hst hts he cw base unit
      w.a w.b w.c w.s w.ca w.cb w.cc w.cs w.pos w.edge w.eq w.side w.apex w.rev_eq
    exact no_witness hF

end
end MF31.Cube

#print axioms MF31.Cube.four_dvd_badCount_correction
