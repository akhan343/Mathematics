module
public import RA18.SwitchCount
@[expose] public section
/-! Exchange counts using an entire nonpositive test subspace. -/
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace RA18.Contact.Switch.Wide
variable {n r : ℕ} {A : Frame (Fin n) r} {w : Fin n → ℝ}
variable {T : Finset (Fin n)} {L : Submodule ℝ (Fin r → ℝ)}

def seen (T : Finset (Fin n)) (L : Submodule ℝ (Fin r → ℝ)) (S : Hit A w) :=
  ∀ x ∈ L, x ≠ 0 → Active T S.val.val (chart T w A *ᵥ x)

abbrev Used (A : Frame (Fin n) r) (w : Fin n → ℝ) (T : Finset (Fin n))
    (L : Submodule ℝ (Fin r → ℝ)) := {S : Hit A w // seen T L S}

structure Tests (A : Frame (Fin n) r) (w : Fin n → ℝ) (T : Finset (Fin n))
    (L : Submodule ℝ (Fin r → ℝ)) (p : Hit A w → Fin r → ℝ) : Prop where
  opt : Extremal A w
  valid : Valid w
  ref : ∀ x ∈ L, balance T (chart T w A *ᵥ x) ≤ 0
  nulls : Nulls A w p
  skip : ∀ S, ¬seen T L S → p S ∈ L ∧ ¬Active T S.val.val (chart T w A *ᵥ p S)

lemma tests (ha : Extremal A w) (hL : ∀ x ∈ L, sample A T x ≤ cost A w x) :
    ∃ p, Tests A w T L p := by
  have hw : Valid w := fun i => ⟨ha.pos i,ha.lt i⟩
  have hb (x) (hx : x ∈ L) : balance T (chart T w A *ᵥ x) ≤ 0 := by
    rw [← score_self _ w,score_chart hw]
    exact sub_nonpos.mpr (hL x hx)
  obtain ⟨z,hz⟩ := ha.ok.nulls
  have hp (S : Hit A w) : ∃ x, (x ≠ 0 ∧ sample A S.val.val x = cost A w x) ∧
      (¬seen T L S → x ∈ L ∧ ¬Active T S.val.val (chart T w A *ᵥ x)) := by
    by_cases hs : seen T L S
    · exact ⟨z S,hz S,fun h => (h hs).elim⟩
    unfold seen at hs
    push Not at hs
    obtain ⟨x,hx,h₀,h₁⟩ := hs
    refine ⟨x,⟨h₀,?_⟩,fun _ => ⟨hx,h₁⟩⟩
    have hu : 0 ≤ score T S.val.val w (chart T w A *ᵥ x) := by
      rw [score_chart hw]
      exact sub_nonneg.mpr (S.property x)
    unfold Active at h₁
    push Not at h₁
    have he := inactive hw _ (hb x hx) hu h₁ w
    rw [score_chart hw] at he
    exact sub_eq_zero.mp he
  choose p hp using hp
  exact ⟨p,ha,hw,hb,fun S => (hp S).1,fun S => (hp S).2⟩

variable {p : Hit A w → Fin r → ℝ}

structure Move (T : Finset (Fin n)) (L : Submodule ℝ (Fin r → ℝ))
    (p : Hit A w → Fin r → ℝ) (V : Frame (Fin n) r)
    (d : Fin n → ℝ) (l : Used A w T L → L) : Prop where
  fix : ∀ x, ∀ i ∈ T, (V *ᵥ x) i = 0
  stay : ∀ x ∈ L, V *ᵥ x = 0
  orth : ∀ x, ∀ z ∈ L, ∑ i, (chart T w A *ᵥ z) i * (V *ᵥ x) i = 0
  linear : ∀ S, ∀ i ∈ S.val.val.val \ T,
    (V *ᵥ p S.val) i - (chart T w A *ᵥ (l S).val) i =
      d i * ((chart T w A *ᵥ p S.val) i / w i)
  slopes : ∀ S, slope T S.val.val.val w (chart T w A *ᵥ p S.val) (chart T w A *ᵥ (l S).val)
           (V *ᵥ p S.val) d 1 = 0

variable {V : Frame (Fin n) r} {d : Fin n → ℝ} {l : Used A w T L → L}

lemma Move.rigid (h : Tests A w T L p) (hn : 0 < n) (q : Move T L p V d l) :
    V = 0 ∧ d = 0 ∧ l = 0 := by
  let y (S : Hit A w) := if a : seen T L S then (l ⟨S,a⟩).val else (0 : Fin r → ℝ)
  suffices V = 0 ∧ d = 0 by
    obtain ⟨hV,hd⟩ := this
    refine ⟨hV,hd,funext fun S => Subtype.ext ?_⟩
    change (l S).val = 0
    by_contra hne
    obtain ⟨i,hi,h₀⟩ := S.property _ (l S).property hne
    have hh := q.linear S i hi
    simp [hV,hd,h₀] at hh
  apply rigid_path (T := T) h.opt hn h.valid h.nulls y
  intro U t ht
  by_cases hs : seen T L U
  · let S : Used A w T L := ⟨U,hs⟩
    have hh := score_bound h.valid ht (h.ref _ (l S).property) (q.fix (p U))
      (q.orth _ _ (l S).property) (l := 1) (U := U.val.val) (u := chart T w A *ᵥ p U)
      (fun i hi => by rw [one_mul]; exact q.linear S i hi)
    rw [score_chart h.valid,(h.nulls U).2,sub_self,q.slopes S,mul_zero,zero_add,zero_sub] at hh
    rw [show y U = (l S).val by simp [y,hs,S] ]
    rw [← moved_vec _ _ _ _ (q.stay _ (l S).property), mul_one] at hh
    exact hh
  obtain ⟨hp,hb⟩ := h.skip U hs
  unfold Active at hb
  push Not at hb
  have hu : 0 ≤ score T U.val.val w (chart T w A *ᵥ p U) := by
    rw [score_chart h.valid]; exact sub_nonneg.mpr (U.property _)
  simp only [y,hs,↓reduceDIte,smul_zero,sub_zero,add_mulVec,smul_mulVec,q.stay _ hp,
    add_zero,inactive h.valid _ (h.ref _ hp) hu hb,magnitude,Pi.zero_apply,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,mul_zero,neg_zero,le_refl]
