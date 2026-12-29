module
public import FR11.ObstructionTwins

/-!
# The selected class and its antipode exhaust the roots

The cover has a section over the two-sphere. A label is marked when it
belongs to the selected class here or at the antipode. This is invariant
on the projective root incidence, so it must hold for all labels.
-/

@[expose] public section
noncomputable section
namespace FR11.Products.Net
open Finset Polynomial
open FR11.Sextic (Fac key quotient_down)
open FR11.ProductCover (S connected_S)
variable {n : ℕ}
variable (N : Net n) (B : SplitTest n)

def anti (d : N.Fact) : N.Fact :=
  ⟨(⟨-(N.signal d).val, by simp⟩, N.factors d,
    ⟨(d.val.2.2.val.1,-d.val.2.2.val.2), by
      rw [Metric.mem_sphere, dist_zero_right, Prod.norm_def, norm_neg]
      exact (Prod.norm_def d.val.2.2.val).symm.trans (FR11.Sextic.fac_norm _)⟩), by
    change C d.val.2.2.val.1 * N.p (-(N.signal d).val) =
      C (-d.val.2.2.val.2) * facProd (N.factors d) univ
    rw [map_neg, map_neg, neg_mul, mul_neg]
    exact congrArg Neg.neg d.property⟩

theorem anti_cont : Continuous N.anti := by unfold anti signal factors; fun_prop
theorem anti_scale (d : N.Fact) : N.scale (N.anti d) = -N.scale d := neg_div _ _
theorem anti_signal (d : N.Fact) : (N.signal (N.anti d)).val = -(N.signal d).val := rfl
theorem anti_factors (d : N.Fact) : N.factors (N.anti d) = N.factors d := rfl

theorem anti_code (d : N.Fact) : N.code B (N.anti d) = N.code B d :=
  N.code_neg B rfl (N.anti_scale d)

theorem anti_color (d : N.Fact) : N.color B (N.anti d) = -N.color B d :=
  N.color_neg B rfl (N.anti_scale d)

theorem descended {f : N.Fact → ℤ} (hc : Continuous f)
    (he : ∀ d d', N.signal d = N.signal d' → f d = f d') (a b : N.Fact) : f a = f b := by
  obtain ⟨g,hg,h⟩ := quotient_down N.signal_cont N.signal_surj hc he
  let : ConnectedSpace S := connected_S
  rw [← h, ← h]
  exact ((IsLocallyConstant.iff_continuous _).mpr hg).apply_eq_of_preconnectedSpace _ _

structure Selection where
  f : S → Fac → ℝ
  covers : ∀ d, ∃ i, N.code B d i = f (N.signal d)
  clopen : ∀ i, IsClopen {d | N.code B d i = f (N.signal d)}

theorem exists_selection [NeZero n] (hc : Continuous (N.color B)) :
    Nonempty (N.Selection B) := by
  obtain ⟨f,hf,hc',ho⟩ := (N.sheets B hc).choice
  exact ⟨⟨f,hc',fun i => ⟨isClosed_eq (N.code_cont B hc i)
    (hf.comp N.signal_cont), ho i⟩⟩⟩

namespace Selection
variable {N : Net n} {B : SplitTest n} (P : N.Selection B)

open Classical in
def pick (d : N.Fact) : Block n :=
  univ.filter (fun i => N.code B d i = P.f (N.signal d))

theorem mem (d : N.Fact) (i : Label n) : i ∈ P.pick d ↔ N.code B d i = P.f (N.signal d) :=
  by simp [pick]

theorem some (d : N.Fact) : ∃ i, i ∈ P.pick d :=
  (P.covers d).imp (fun i h => (P.mem d i).mpr h)

theorem same {d d' : N.Fact} (h : N.signal d = N.signal d')
    {e : Equiv.Perm (Label n)} (he : ∀ i, key (N.factors d i) = key (N.factors d' (e i)))
    (i : Label n) : i ∈ P.pick d ↔ e i ∈ P.pick d' := by
  rw [P.mem, P.mem, h, N.code_relabel B h he i]

theorem relabel {d d' : N.Fact} (h : N.signal d = N.signal d')
    {e : Equiv.Perm (Label n)} (he : ∀ i, key (N.factors d i) = key (N.factors d' (e i))) :
    (P.pick d).map e.toEmbedding = P.pick d' := by
  ext i
  rw [mem_map_equiv, P.same h he, Equiv.apply_symm_apply]

theorem flag_cont (i : Label n) : Continuous (fun d => if i ∈ P.pick d then (1 : ℤ) else 0) := by
  have hs : {d | i ∈ P.pick d} = {d | N.code B d i = P.f (N.signal d)} :=
    Set.ext fun d => P.mem d i
  apply Continuous.if _ continuous_const continuous_const
  simp [hs, (P.clopen i).frontier_eq]

def flags (d : N.Fact) (i : Label n) : ℤ := if i ∈ P.pick d then 1 else 0
theorem flags_cont : Continuous P.flags := continuous_pi P.flag_cont

def decode (z : Label n → ℤ) : Block n := univ.filter fun i => z i = 1

theorem decoded (d : N.Fact) : decode (P.flags d) = P.pick d := by
  ext i
  simp [decode, flags]

theorem card (a b : N.Fact) : (P.pick a).card = (P.pick b).card := by
  have hc : Continuous (fun d => ((P.pick d).card : ℤ)) := by
    have h : Continuous (fun z : Label n → ℤ => ((decode z).card : ℤ)) :=
      continuous_of_discreteTopology
    simpa only [Function.comp_def, P.decoded] using h.comp P.flags_cont
  have he (d d' : N.Fact) (h : N.signal d = N.signal d') :
      ((P.pick d).card : ℤ) = (P.pick d').card := by
    obtain ⟨e,he⟩ := N.perm h
    rw [← P.relabel h he, card_map]
  exact_mod_cast N.descended hc he a b

theorem val_cont (hc : Continuous (N.color B)) :
    Continuous (fun d => N.color B d (P.pick d)) := by
  have h : Continuous (fun z : Color n × (Label n → ℤ) => z.1 (decode z.2)) :=
    continuous_of_discreteTopology
  simpa only [Function.comp_def, P.decoded] using h.comp (hc.prodMk P.flags_cont)

theorem val (hc : Continuous (N.color B)) (a b : N.Fact) :
    N.color B a (P.pick a) = N.color B b (P.pick b) := by
  refine N.descended (P.val_cont hc) ?_ a b
  intro d d' h
  obtain ⟨e,he⟩ := N.perm h
  rw [N.color_relabel B h he, P.relabel h he]

theorem antipode_mem (d : N.Fact) (i : Label n) :
    i ∈ P.pick (N.anti d) ↔ N.code B d i = P.f (N.signal (N.anti d)) := by
  rw [P.mem, N.anti_code]

theorem cover [NeZero n] (d : N.Fact) (i : Label n) :
    i ∈ P.pick d ∨ i ∈ P.pick (N.anti d) := by
  let F : N.Fact × Label n → ℤ := fun a =>
    if a.2 ∈ P.pick a.1 ∨ a.2 ∈ P.pick (N.anti a.1) then 1 else 0
  have cont : Continuous F := by
    apply continuous_prod_of_discrete_right.mpr
    intro j
    have h : IsClopen {a | j ∈ P.pick a} := by
      simp only [P.mem]
      exact P.clopen j
    have h' : IsClopen {a | j ∈ P.pick a ∨ j ∈ P.pick (N.anti a)} :=
      h.union (h.preimage N.anti_cont)
    apply Continuous.if _ continuous_const continuous_const
    simp [h'.frontier_eq]
  have sameMark (a b : N.Fact × Label n) (h : N.signal a.1 = N.signal b.1)
      (hy : N.factors a.1 a.2 = N.factors b.1 b.2) : F a = F b := by
    obtain ⟨e,he⟩ := N.perm h
    obtain ⟨e',hi,he'⟩ := match_anchor hy e he
    have ha : N.signal (N.anti a.1) = N.signal (N.anti b.1) :=
      Subtype.ext (by rw [N.anti_signal, N.anti_signal, h])
    have hk : ∀ j, key (N.factors (N.anti a.1) j) =
        key (N.factors (N.anti b.1) (e' j)) := he'
    simp only [F, P.same h he', P.same ha hk, hi]
  have opp (a b : N.Fact × Label n) (h : (N.signal b.1).val = -(N.signal a.1).val)
      (hy : N.factors b.1 = N.factors a.1) (hc : N.scale b.1 = -N.scale a.1)
      (hi : a.2 = b.2) : F a = F b := by
    have e : N.signal b.1 = N.signal (N.anti a.1) := Subtype.ext h
    have e' : N.signal (N.anti b.1) = N.signal a.1 :=
      Subtype.ext (by rw [N.anti_signal,h,neg_neg])
    apply if_congr _ rfl rfl
    rw [P.antipode_mem, P.antipode_mem, P.mem, P.mem, N.code_neg B hy hc, hi, e', e, or_comm]
  obtain ⟨j,hj⟩ := P.some d
  have he := N.mark_invariant cont sameMark opp (d,i) (d,j)
  by_cases hi : i ∈ P.pick d
  · exact Or.inl hi
  · exact Or.inr (by simpa [F, hj, hi] using he)

theorem compl [NeZero n] (d : N.Fact) (h : P.pick d ≠ univ) :
    P.pick (N.anti d) = (P.pick d)ᶜ := by
  ext i
  rw [mem_compl]
  constructor
  · intro hi hi'
    have eq : P.f (N.signal d) = P.f (N.signal (N.anti d)) :=
      ((P.mem d i).mp hi').symm.trans ((P.antipode_mem d i).mp hi)
    apply h
    ext j
    rw [iff_true_intro (mem_univ j), iff_true]
    rcases P.cover d j with hj | hj
    · exact hj
    · rw [P.mem, eq]
      exact (P.antipode_mem d j).mp hj
  · exact (P.cover d i).resolve_left

end Selection
end FR11.Products.Net
