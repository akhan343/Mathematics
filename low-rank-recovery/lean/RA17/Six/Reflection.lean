module

public import RA17.Six.Compression
public import RA17.Six.Kernel

/-!
# Reflection across an orthogonal design

Compress a design D to a pencil P of size d, then restrict and quotient
the transposed design to obtain size N-d without increasing any corank.
This gives a reflection analogue of the usual block-diagonal extension.
-/

@[expose] public section
noncomputable section

namespace RA17.Reflection

open Matrix Module
variable {N d k c m : ℕ}

lemma inject_ker (Q : V N →ₗ[ℝ] V d) :
    ∃ Z : V (N-d) →ₗ[ℝ] V N, Function.Injective Z ∧ ∀ v, Q (Z v) = 0 := by
  have hs := Q.finrank_range_add_finrank_ker
  have hle : finrank ℝ Q.range ≤ d := by simpa [V] using Q.range.finrank_le
  rw [finrank_pi, Fintype.card_fin] at hs
  have he : finrank ℝ (V (N-d)) ≤ finrank ℝ Q.ker := by
    rw [finrank_pi,Fintype.card_fin]; omega
  obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp he
  exact ⟨Q.ker.subtype.comp j,Q.ker.subtype_injective.comp hj,fun v => (j v).property⟩

lemma quotient (G : V d →ₗ[ℝ] V N) (hg : Function.Injective G) :
    ∃ R : V N →ₗ[ℝ] V (N-d), R.ker = G.range := by
  have hdim : finrank ℝ (V N ⧸ G.range) = N-d := by
    rw [Submodule.finrank_quotient,LinearMap.finrank_range_of_inj hg]
    simp [V]
  let e := (finBasisOfFinrankEq ℝ (V N ⧸ G.range) hdim).equivFun
  refine ⟨e.toLinearMap.comp G.range.mkQ,?_⟩
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr e.injective),
    Submodule.ker_mkQ]

def dualBlock (D : Clifford.Design k N) (Z : V m →ₗ[ℝ] V N)
    (R : V N →ₗ[ℝ] V m) : Pencil k m where
  toFun x := LinearMap.toMatrix' (R.comp (((D.pencil x)ᵀ).mulVecLin.comp Z))
  map_add' x y := by
    rw [map_add,transpose_add,mulVecLin_add,LinearMap.add_comp,LinearMap.comp_add,map_add]
  map_smul' a x := by
    have h (A : Mat N) : (a • A).mulVecLin = a • A.mulVecLin := by
      apply LinearMap.ext
      intro v
      exact smul_mulVec a A v
    rw [map_smul,transpose_smul,h,LinearMap.smul_comp,LinearMap.comp_smul,map_smul]
    rfl

lemma dualBlock_apply (D : Clifford.Design k N) (Z : V m →ₗ[ℝ] V N)
    (R : V N →ₗ[ℝ] V m) (x : V k) (v : V m) :
    dualBlock D Z R x *ᵥ v = R ((D.pencil x)ᵀ *ᵥ Z v) := by
  simp only [dualBlock, LinearMap.coe_mk, AddHom.coe_mk,LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,mulVecLin_apply]

/-- Pointwise corank comparison, with no smoothness or existence hypotheses
on a family of sections. -/
lemma dualBlock_corank (D : Clifford.Design k N) (P : Pencil k d)
    (G : V d →ₗ[ℝ] V N) (Q : V N →ₗ[ℝ] V d)
    (he : ∀ x v, Q (D.pencil x *ᵥ G v) = P x *ᵥ v)
    (Z : V m →ₗ[ℝ] V N) (hz : Function.Injective Z) (hQZ : ∀ v, Q (Z v) = 0)
    (R : V N →ₗ[ℝ] V m) (hr : R.ker = G.range)
    (x : V k) (hx : x ≠ 0) :
    m - (dualBlock D Z R x).rank ≤ d - (P x).rank := by
  let K := (dualBlock D Z R x).mulVecLin.ker
  let T := (D.pencil x)ᵀ.mulVecLin.comp (Z.comp K.subtype)
  have hi : Function.Injective (D.pencil x)ᵀ.mulVecLin := by
    apply (rank_eq_card_iff_mulVec_injective _).mp
    rw [rank_transpose,D.rank x hx,Fintype.card_fin]
  have ht : Function.Injective T := hi.comp (hz.comp K.subtype_injective)
  have hl : T.range ≤ (P x).mulVecLin.ker.map G := by
    rintro _ ⟨v,rfl⟩
    have hv : dualBlock D Z R x *ᵥ (v : V m) = 0 := v.property
    rw [dualBlock_apply,← LinearMap.mem_ker,hr] at hv
    obtain ⟨y,hy⟩ := hv
    refine ⟨y,?_,hy⟩
    change P x *ᵥ y = 0
    rw [← he, hy, mulVec_mulVec,
      D.gram_rev, smul_mulVec, one_mulVec, map_smul,hQZ,smul_zero]
  have h := (Submodule.finrank_mono hl).trans (Submodule.finrank_map_le _ _)
  rw [LinearMap.finrank_range_of_inj ht] at h
  simpa only [K,finrank_ker_mulVecLin,Fintype.card_fin] using h

/-- Reflection of an arbitrary pencil through a large enough design, preserving
the entire parameter space and not increasing the corank in any direction. -/
theorem reflected_pencil (D : Clifford.Design k N) (P : Pencil k d)
    (hk : 0 < k) (hn : d*k ≤ N) :
    ∃ F : Pencil k (N-d), ∀ x, x ≠ 0 → N-d - (F x).rank ≤ d - (P x).rank := by
  obtain ⟨G,Q,hg,he⟩ := compression D P hk hn
  obtain ⟨Z,hz,hqz⟩ := inject_ker Q
  obtain ⟨R,hr⟩ := quotient G hg
  exact ⟨dualBlock D Z R,dualBlock_corank D P G Q he Z hz hqz R hr⟩

/-- If M(d,c) ≥ k and there is an order-N orthogonal design in k variables
with N ≥ d*k, then M(N-d,c) ≥ k whenever c ≤ N-d. -/
theorem reflection (D : Clifford.Design k N) (h : k ≤ M d c)
    (hn : d*k ≤ N) (hc : c ≤ N-d) : k ≤ M (N-d) c := by
  by_cases hk : k = 0
  · exact hk ▸ Nat.zero_le _
  obtain ⟨P,hP⟩ := Transport.le_M_iff.mp h
  obtain ⟨F,hF⟩ := reflected_pencil D P (Nat.pos_of_ne_zero hk) hn
  refine Transport.le_M_iff.mpr ⟨F,fun x hx => ?_⟩
  have hp := hP x hx
  have hf := hF x hx
  have hd := (P x).rank_le_width
  omega

#print axioms dualBlock_corank
#print axioms reflected_pencil
#print axioms reflection

/-- Reflection into any sufficiently large representative of the opposite
residue class. The hypothesis bounds the sum of the two sizes. -/
theorem reflect_mod (D : Clifford.Design k N) {a b : ℕ}
    (h : k ≤ M a c) (hd : N ∣ a + b) (hs : a*k ≤ a+b) (hc : c ≤ b) :
    k ≤ M b c := by
  obtain ⟨s,hs'⟩ := hd
  have he : N*s - a = b := by omega
  simpa only [he] using reflection (D.inflate s) h (hs.trans_eq hs') (by omega)

/-- At any fixed corank and design period, the eventually feasible residues
are invariant under negation. The cutoff is existential. -/
theorem eventual_symmetry (D : Clifford.Design k N) (hn : 0 < N) (c : ℕ) :
    ∃ B : ℕ, ∀ a b : ℕ, B ≤ a → B ≤ b →
      (a ≡ b [MOD N] ∨ N ∣ a+b) → (k ≤ M a c ↔ k ≤ M b c) := by
  classical
  let P (r d : ℕ) := c ≤ d ∧ d % N = r ∧ k ≤ M d c
  let f (r : ℕ) := if h : ∃ d, P r d then Nat.find h else 0
  let m := (Finset.range N).sup f
  let B := c + m * k
  have hcb : c ≤ B := Nat.le_add_right _ _
  have lift_one : ∀ a b, B ≤ a → B ≤ b → N ∣ a+b → k ≤ M a c → k ≤ M b c := by
    intro a b ha hb hab hak
    have hex : ∃ d, P (a%N) d := ⟨a,hcb.trans ha,rfl,hak⟩
    have hf : P (a%N) (f (a%N)) := by
      simp only [f,dite_eq_left hex]
      exact Nat.find_spec hex
    have hle : f (a%N) ≤ m := Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.mod_lt a hn))
    have hmul := Nat.mul_le_mul_right k hle
    have hmod : f (a%N) ≡ a [MOD N] := hf.2.1
    exact reflect_mod D hf.2.2 (((hmod.add_right b).dvd_iff dvd_rfl).mpr hab)
      (by unfold B at hb; omega) (hcb.trans hb)
  have lift_both : ∀ a b, B ≤ a → B ≤ b → N ∣ a+b → (k ≤ M a c ↔ k ≤ M b c) := by
    intro a b ha hb hab
    exact ⟨lift_one a b ha hb hab,lift_one b a hb ha (by rwa [add_comm])⟩
  refine ⟨B, fun a b ha hb h => ?_⟩
  rcases h with h | h
  · let z := N*(a+B) - a
    have hle : a+B ≤ N*(a+B) := Nat.le_mul_of_pos_left _ hn
    have hz : B ≤ z := by unfold z; omega
    have haz : N ∣ a+z := ⟨a+B, by unfold z; omega⟩
    have hbz := ((h.add_right z).dvd_iff dvd_rfl).mp haz
    exact (lift_both a z ha hz haz).trans (lift_both b z hb hz hbz).symm
  · exact lift_both a b ha hb h

/-- Reflected size-six pencils give one fewer measurement than the
complex threshold on the negative residue class. -/
theorem minus_six (s : ℕ) (hs : 0 < s) : 17 ≤ M (256*s-6) 4 := by
  let D : Clifford.Design 17 (256*s) := (Clifford.family 2 0 s (by decide) hs).toDesign
  exact reflection D Six.seventeen_le (by omega) (by omega)

/-- The companion positive class follows from block summation. -/
theorem plus_six (s : ℕ) : 17 ≤ M (256*s+6) 4 := by
  by_cases hs : s = 0
  · simpa [hs] using Six.seventeen_le
  have h : 17 ≤ M (256*s) 1 :=
    Clifford.hurwitz_radon_le_M (a:=2) (b:=0) (by decide) (Nat.pos_of_ne_zero hs) (le_refl 1)
  exact (le_min h Six.seventeen_le).trans (Transport.synchronize (by decide) (by decide))

theorem mu_minus_six (s : ℕ) (hs : 0 < s) :
    mu (256*s-6) (128*s-5) ≤ (256*s-6)^2 - 17 := by
  rw [mu_eq_sq_sub_M (by omega : 2*(128*s-5) < 256*s-6),
    show 256*s-6-2*(128*s-5) = 4 from by omega]
  exact Nat.sub_le_sub_left (minus_six s hs) _

theorem mu_plus_six (s : ℕ) :
    mu (256*s+6) (128*s+1) ≤ (256*s+6)^2 - 17 := by
  rw [mu_eq_sq_sub_M (by omega : 2*(128*s+1) < 256*s+6),
    show 256*s+6-2*(128*s+1) = 4 from by omega]
  exact Nat.sub_le_sub_left (plus_six s) _

#print axioms reflect_mod
#print axioms eventual_symmetry
#print axioms minus_six
#print axioms plus_six
#print axioms mu_minus_six
#print axioms mu_plus_six
end RA17.Reflection

