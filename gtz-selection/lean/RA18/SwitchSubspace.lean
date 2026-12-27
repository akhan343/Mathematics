module
public import RA18.SwitchWide
@[expose] public section
/-! Exchange counts using an entire nonpositive test subspace. -/
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace RA18.Contact.Switch.Wide
variable {n r : ℕ} {A : Frame (Fin n) r} {w : Fin n → ℝ}
variable {T : Finset (Fin n)} {L : Submodule ℝ (Fin r → ℝ)}

lemma gain_add (T U : Finset (Fin n)) (w u b v d b' v' d' : Fin n → ℝ) :
    slope T U w u (b+b') (v+v') (d+d') 1 =
      slope T U w u b v d 1 + slope T U w u b' v' d' 1 := by
  unfold slope
  rw [show ∀ a b c d e f : ℝ, (a+b+c)+(d+e+f)=a+d+(b+e)+(c+f)
       from fun _ _ _ _ _ _ => by ring,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  simp only [Pi.add_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals apply sum_congr rfl; intros; ring

lemma gain_mul (T U : Finset (Fin n)) (w u b v d : Fin n → ℝ) (a : ℝ) :
    slope T U w u (a • b) (a • v) (a • d) 1 = a * slope T U w u b v d 1 := by
  simp only [slope,mul_add,mul_sum,Pi.smul_apply,smul_eq_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals apply sum_congr rfl; intros; ring

abbrev QuotientMap (n : ℕ) (L : Submodule ℝ (Fin r → ℝ)) :=
  ((Fin r → ℝ) ⧸ L) →ₗ[ℝ] Fin n → ℝ

abbrev Mask (A : Frame (Fin n) r) (w : Fin n → ℝ)
    (T : Finset (Fin n)) (L : Submodule ℝ (Fin r → ℝ)) :=
  Σ S : Used A w T L, ↥(S.val.val.val \ T)

abbrev Source (A : Frame (Fin n) r) (w : Fin n → ℝ)
    (T : Finset (Fin n)) (L : Submodule ℝ (Fin r → ℝ)) :=
  QuotientMap n L × (Fin n → ℝ) × (Used A w T L → L)

abbrev Target (A : Frame (Fin n) r) (w : Fin n → ℝ)
    (T : Finset (Fin n)) (L : Submodule ℝ (Fin r → ℝ)) :=
  (((Fin r → ℝ) ⧸ L) →ₗ[ℝ] (T → ℝ) × (L →ₗ[ℝ] ℝ)) ×
    (Mask A w T L → ℝ) × (Used A w T L → ℝ)

def constraint (T : Finset (Fin n)) (L : Submodule ℝ (Fin r → ℝ))
    (B : Frame (Fin n) r) : (Fin n → ℝ) →ₗ[ℝ] (T → ℝ) × (L →ₗ[ℝ] ℝ) :=
  LinearMap.prod (LinearMap.pi fun i => LinearMap.proj i.val)
    ((LinearMap.llcomp ℝ L (Fin n → ℝ) ℝ).flip (B.mulVecLin.comp L.subtype) ∘ₗ
      dotProductBilin ℝ ℝ)

def equations (T : Finset (Fin n)) (L : Submodule ℝ (Fin r → ℝ))
    (p : Hit A w → Fin r → ℝ) : Source A w T L →ₗ[ℝ] Target A w T L where
  toFun m :=
    ((constraint T L (chart T w A)).comp m.1,
     fun z => m.1 (L.mkQ (p z.1.val)) z.2.val - (chart T w A *ᵥ (m.2.2 z.1).val) z.2.val -
       m.2.1 z.2.val * ((chart T w A *ᵥ p z.1.val) z.2.val / w z.2.val),
     fun S => slope T S.val.val.val w (chart T w A *ᵥ p S.val)
         (chart T w A *ᵥ (m.2.2 S).val) (m.1 (L.mkQ (p S.val))) m.2.1 1)
  map_add' := by
    rintro ⟨M,d,l⟩ ⟨N,e,k⟩
    refine Prod.ext ?_ (Prod.ext (funext fun z => ?_) (funext fun S => ?_))
    · exact LinearMap.comp_add _ _ _
    · simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,Pi.add_apply,
        Submodule.coe_add,mulVec_add]
      ring
    simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,Pi.add_apply,
      Submodule.coe_add,mulVec_add,gain_add]
  map_smul' := by
    rintro c ⟨M,d,l⟩
    simp only [RingHom.id_apply]
    refine Prod.ext ?_ (Prod.ext (funext fun z => ?_) (funext fun S => ?_))
    · exact LinearMap.comp_smul _ _ _
    · simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,Pi.smul_apply,
        Submodule.coe_smul_of_tower,mulVec_smul,smul_eq_mul]
      ring
    simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,Pi.smul_apply,
      Submodule.coe_smul_of_tower,mulVec_smul,gain_mul,smul_eq_mul]


theorem injective {p : Hit A w → Fin r → ℝ} (h : Tests A w T L p)
    (hn : 0 < n) : Function.Injective (equations T L p) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨M,d,l⟩ he
  simp only [equations,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_eq_zero,funext_iff,
    Pi.zero_apply,sub_eq_zero] at he
  obtain ⟨hM,hY,hS⟩ := he
  let V := LinearMap.toMatrix' (M.comp L.mkQ)
  have ev (x) : V *ᵥ x = M (L.mkQ x) := LinearMap.toMatrix'_mulVec _ x
  have hc (x) : constraint T L (chart T w A) (M x) = 0 :=
    LinearMap.congr_fun hM x
  have mv : Move T L p V d l := by
    constructor
    · intro x i hi
      rw [ev]
      exact congrFun (congrArg Prod.fst (hc (L.mkQ x))) ⟨i,hi⟩
    · intro x hx
      rw [ev,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero L).mpr hx,map_zero]
    · intro x z hz
      rw [ev]
      change (chart T w A *ᵥ z) ⬝ᵥ M (L.mkQ x) = 0
      rw [dotProduct_comm]
      exact LinearMap.congr_fun (congrArg Prod.snd (hc (L.mkQ x))) ⟨z,hz⟩
    · intro S i hi
      rw [ev]
      exact hY ⟨S,i,hi⟩
    intro S
    rw [ev]
    exact hS S
  obtain ⟨hV,hd,hl⟩ := mv.rigid h hn
  have hz : M = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := L.mkQ_surjective x
    rw [← ev,hV,zero_mulVec]
    rfl
  exact Prod.ext hz (Prod.ext hd hl)

theorem sizes (ha : Extremal A w) (hn : 0 < n)
    (hL : ∀ x ∈ L, sample A T x ≤ cost A w x) :
    (r - finrank ℝ L) * n + n + Fintype.card (Used A w T L) * finrank ℝ L ≤
    (r - finrank ℝ L) * (T.card + finrank ℝ L) +
      (∑ S : Used A w T L, (S.val.val.val \ T).card) + Fintype.card (Used A w T L) := by
  obtain ⟨p,hp⟩ := tests ha hL
  have hs := LinearMap.finrank_le_finrank_of_injective (injective hp hn)
  have eq := L.finrank_quotient_add_finrank
  simp only [finrank_pi,Fintype.card_fin] at eq
  have eq' : finrank ℝ ((Fin r → ℝ) ⧸ L) = r - finrank ℝ L := by omega
  simp only [Source,Target,QuotientMap,Mask,finrank_prod,finrank_linearMap,finrank_pi,
    Fintype.card_fin,Fintype.card_sigma,Fintype.card_coe,finrank_self,mul_one,eq'] at hs
  have hi : finrank ℝ (Used A w T L → ↥L) = Fintype.card (Used A w T L) * finrank ℝ L := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [hi] at hs
  omega

lemma capacity (ha : Extremal A w)
    (hL : ∀ x ∈ L, sample A T x ≤ cost A w x) : finrank ℝ L ≤ Tᶜ.card := by
  let f : L →ₗ[ℝ] (↥(Tᶜ : Finset (Fin n)) → ℝ) :=
    (LinearMap.pi fun i => LinearMap.proj i.val) ∘ₗ ((chart T w A).mulVecLin.comp L.subtype)
  have hh : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    intro x hx
    by_contra hn
    have hw : Valid w := fun i => ⟨ha.pos i,ha.lt i⟩
    have hb : balance T (chart T w A *ᵥ x.val) ≤ 0 := by
      rw [← score_self _ w,score_chart hw]
      exact sub_nonpos.mpr (hL _ x.property)
    obtain ⟨i,hi,h₀⟩ := active_anchor ha.rank hw (fun h => hn (Subtype.ext h)) hb
    exact h₀ (congrFun hx ⟨i,mem_compl.mpr hi⟩)
  simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hh

end RA18.Contact.Switch.Wide

namespace RA18.Contact
variable {n r : ℕ} {A : Frame (Fin n) r} {w : Fin n → ℝ}
open Switch.Wide

/-- If an entire subspace is nonpositive for a rectangular selection,
every contact pays only for switches in excess of the subspace dimension minus one. -/
theorem Extremal.subspace (ha : Extremal A w) (hn : 0 < n) (T : Finset (Fin n))
    (L : Submodule ℝ (Fin r → ℝ)) (hL : ∀ x ∈ L, sample A T x ≤ Contact.cost A w x) :
    n + (r - finrank ℝ L) * (Tᶜ.card - finrank ℝ L) ≤
      ∑ S : Hit A w, ((S.val.val \ T).card + 1 - finrank ℝ L) := by
  let f (S : Hit A w) := (S.val.val \ T).card + 1 - finrank ℝ L
  let e : Used A w T L ↪ Hit A w := ⟨Subtype.val,Subtype.val_injective⟩
  have hcut : (∑ S : Used A w T L, f S.val) ≤ ∑ S : Hit A w, f S := by
    have hh := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ (univ.map e))
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_map] at hh
    exact hh
  apply le_trans _ hcut
  have h := sizes ha hn hL
  have hsum : (∑ S : Used A w T L, (S.val.val.val \ T).card) + Fintype.card (Used A w T L) ≤
      (∑ S : Used A w T L, f S.val) + Fintype.card (Used A w T L) * finrank ℝ L := by
    have hle : (∑ S : Used A w T L, ((S.val.val.val \ T).card + 1)) ≤
        ∑ S : Used A w T L, (f S.val + finrank ℝ L) :=
      sum_le_sum fun S _ => by unfold f; omega
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ] using hle
  have hq := capacity ha hL
  have hg : T.card + Tᶜ.card = n := by simp
  have hk : (r - finrank ℝ L) * n =
      (r - finrank ℝ L) * (T.card + finrank ℝ L) +
      (r - finrank ℝ L) * (Tᶜ.card - finrank ℝ L) := by
    rw [← Nat.left_distrib]
    exact congrArg (fun x => (r - finrank ℝ L) * x) (by omega)
  omega

#print axioms Extremal.subspace
end RA18.Contact
