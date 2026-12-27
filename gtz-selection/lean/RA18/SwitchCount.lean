module
public import RA18.SwitchMotion
@[expose] public section
/-! An injection into a product of scalar equation spaces. Each contact
pays one scalar per inserted row, after canceling one free displacement. -/
open Matrix Finset Filter Topology
open scoped Classical
noncomputable section
namespace RA18.Contact
variable {n r : ℕ} {A : Frame (Fin n) r} {w : Fin n → ℝ}

namespace Switch
variable {T : Finset (Fin n)} {x : Fin r → ℝ} {p : Hit A w → Fin r → ℝ}

lemma slope_add (T U : Finset (Fin n)) (w u b v d v' d' : Fin n → ℝ) (l l' : ℝ) :
    slope T U w u b (v+v') (d+d') (l+l') =
      slope T U w u b v d l + slope T U w u b v' d' l' := by
  unfold slope
  rw [show ∀ a b c d e f : ℝ, (a+b+c)+(d+e+f)=a+d+(b+e)+(c+f)
       from fun _ _ _ _ _ _ => by ring,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  simp only [Pi.add_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals apply sum_congr rfl; intros; ring

lemma slope_mul (T U : Finset (Fin n)) (w u b v d : Fin n → ℝ) (l a : ℝ) :
    slope T U w u b (a • v) (a • d) (a*l) = a * slope T U w u b v d l := by
  simp only [slope,mul_add,mul_sum,Pi.smul_apply,smul_eq_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals apply sum_congr rfl; intros; ring

abbrev Param (A : Frame (Fin n) r) (w : Fin n → ℝ) :=
  Frame (Fin n) r × (Fin n → ℝ) × (Hit A w → ℝ)
abbrev Swaps (A : Frame (Fin n) r) (w : Fin n → ℝ) (T : Finset (Fin n)) :=
  Σ S : Hit A w, ↥(S.val.val \ T)
abbrev Out (A : Frame (Fin n) r) (w : Fin n → ℝ) (T : Finset (Fin n)) (j : Fin r) :=
  (T × Fin r → ℝ) × (↥(Tᶜ : Finset (Fin n)) → ℝ) × (↥(univ.erase j) → ℝ) ×
    (Swaps A w T → ℝ) × (Hit A w → ℝ)

def system (T : Finset (Fin n)) (x : Fin r → ℝ) (p : Hit A w → Fin r → ℝ) (j : Fin r) :
    Param A w →ₗ[ℝ] Out A w T j where
  toFun m :=
    (fun z => m.1 z.1 z.2,fun i => (m.1 *ᵥ x) i.val,
     fun k => ∑ i, (chart T w A *ᵥ x) i * m.1 i k.val,
     fun z => (m.1 *ᵥ p z.1) z.2.val - m.2.2 z.1 * (chart T w A *ᵥ x) z.2.val -
       m.2.1 z.2.val * ((chart T w A *ᵥ p z.1) z.2.val / w z.2.val),
     fun S => if Active T S.val.val (chart T w A *ᵥ x)
       then slope T S.val.val w (chart T w A *ᵥ p S) (chart T w A *ᵥ x)
         (m.1 *ᵥ p S) m.2.1 (m.2.2 S) else m.2.2 S)
  map_add' := by
    rintro ⟨M,d,l⟩ ⟨N,e,k⟩
    refine Prod.ext (funext fun z => rfl) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun z => ?_) (funext fun S => ?_))))
    · exact congrFun (add_mulVec M N x) _
    · simp [mul_add,sum_add_distrib]
    · simp only [Prod.fst_add,Prod.snd_add,add_mulVec,Pi.add_apply]
      ring
    simp only [Prod.fst_add,Prod.snd_add,add_mulVec,Pi.add_apply,slope_add]
    split <;> rfl
  map_smul' := by
    rintro c ⟨M,d,l⟩
    simp only [RingHom.id_apply]
    refine Prod.ext (funext fun z => rfl) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun z => ?_) (funext fun S => ?_))))
    · exact congrFun (smul_mulVec c M x) _
    · simp
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    · simp only [Prod.smul_fst,Prod.smul_snd,smul_mulVec,Pi.smul_apply,smul_eq_mul]
      ring
    simp only [Prod.smul_fst,Prod.smul_snd,smul_mulVec,Pi.smul_apply,smul_eq_mul,slope_mul]
    split <;> rfl

theorem injective (h : Setup A w T x p) (j : Fin r) (hj : x j ≠ 0) :
    Function.Injective (system T x p j) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨V,d,l⟩ he
  simp only [system,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_eq_zero,funext_iff,
    Pi.zero_apply] at he
  obtain ⟨h1,h2,h3,h4,h5⟩ := he
  have hi (i) (hi : i ∈ T) (k) : V i k = 0 := h1 (⟨i,hi⟩,k)
  have hx : V *ᵥ x = 0 := by
    ext i
    by_cases hi' : i ∈ T
    · simp [mulVec,dotProduct,hi i hi']
    exact h2 ⟨i,mem_compl.mpr hi'⟩
  have ho (k : Fin r) : ∑ i, (chart T w A *ᵥ x) i * V i k = 0 := by
    by_cases hkj : k = j
    · subst k
      have hs : ∑ k, (∑ i, (chart T w A *ᵥ x) i * V i k) * x k = 0 := by
        simp only [sum_mul,mul_assoc]
        rw [sum_comm]
        simp only [← mul_sum]
        exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun hx i)
      rw [sum_eq_single j] at hs
      · exact (mul_eq_zero.mp hs).resolve_right hj
      · intro k _ hk
        exact mul_eq_zero_of_left (h3 ⟨k,mem_erase.mpr ⟨hk,mem_univ k⟩⟩) _
      simp
    exact h3 ⟨k,mem_erase.mpr ⟨hkj,mem_univ k⟩⟩
  obtain ⟨rfl,rfl,rfl⟩ := Motion.rigid h (V:=V) (d:=d) (l:=l)
    ⟨hi,hx,ho,fun S i hh => sub_eq_zero.mp (h4 ⟨S,⟨i,hh⟩⟩),h5⟩
  rfl

theorem count (h : Setup A w T x p) (hs : T.card = r) :
    r*(n-r)+1 ≤ ∑ S : Hit A w, (S.val.val \ T).card := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! hh
    exact h.anchor (funext hh)
  have hc := LinearMap.finrank_le_finrank_of_injective (injective h j hj)
  simp only [Param,Out,Frame,Module.finrank_matrix,Module.finrank_pi,Module.finrank_prod,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_compl,card_erase_of_mem
    (mem_univ j),card_univ,hs,Module.finrank_self,mul_one,Swaps,Fintype.card_sigma] at hc
  have hr : r ≤ n := by simpa [hs] using card_le_univ T
  rw [Nat.mul_sub,Nat.mul_comm r n]
  have hh : r*r ≤ n*r := Nat.mul_le_mul_right r hr
  have hj' := j.isLt
  omega

end Switch

theorem Extremal.switches (h : Extremal A w) (T : Choice (Fin n) r) :
    r*(n-r)+1 ≤ ∑ S : Hit A w, (S.val.val \ T.val).card := by
  obtain ⟨x,p,hp⟩ := Switch.setup h T
  exact Switch.count hp T.property

#print axioms Extremal.switches
end RA18.Contact
