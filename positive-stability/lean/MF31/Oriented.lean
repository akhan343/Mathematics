module
public import MF31.Profile
/-! Signed cubical differences with coefficients in the field of three elements.
The list records the order in which coordinates were fixed. -/
@[expose] public section
namespace MF31.Cube.Ternary
noncomputable section
open Function
variable {m : ℕ}

abbrev K := ZMod 3
abbrev Test (m : ℕ) := List (Axis m) → K
abbrev Dual (m : ℕ) := Test m →+ K
abbrev Form (m : ℕ) := Cell m → Dual m

def Alt (w : Test m) := ∀ (a b : List (Axis m)) (i j : Axis m),
    w (a ++ i::j::b) = -w (a ++ j::i::b)

def ins (i : Axis m) : Test m →+ Test m where
  toFun w l := w (i::l)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem Alt.inside {w : Test m} (hw : Alt w) (i : Axis m) : Alt (ins i w) :=
  fun a b j k => hw (i::a) b j k

def diff (i : Axis m) (f : Form m) (c : Cell m) : Dual m :=
  (f (tr i hi c) - f (tr i lo c)).comp (ins i)
def bd (f : Form m) : Form m := fun c => ∑ i, diff i f c

theorem diff_apply (i : Axis m) (f : Form m) (c : Cell m) (w : Test m) :
    diff i f c w = f (tr i hi c) (ins i w) - f (tr i lo c) (ins i w) := rfl

theorem bd_apply (f : Form m) (c : Cell m) (w : Test m) :
    bd f c w = ∑ i, diff i f c w := by simp [bd]

theorem bd_sub (f g : Form m) : bd (f-g) = bd f - bd g := by
  funext c
  ext w
  simp only [Pi.sub_apply,AddMonoidHom.sub_apply,bd_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [diff_apply,Pi.sub_apply,AddMonoidHom.sub_apply]
  abel

theorem bd_add (f g : Form m) : bd (f+g) = bd f + bd g := by
  exact sub_eq_iff_eq_add.mp (by rw [←bd_sub,add_sub_cancel_right])

theorem diff_skew (i j : Axis m) (f : Form m) (c : Cell m) {w : Test m} (hw : Alt w) :
    diff i (diff j f) c w = -diff j (diff i f) c w := by
  by_cases he : i = j
  · subst j
    simp [diff_apply,tr,hi,lo]
  have h : ins j (ins i w) = -ins i (ins j w) := funext fun l => hw [] l i j
  simp only [diff_apply,h,map_neg,tr_comm he]
  abel

theorem twice (f : Form m) (c : Cell m) {w : Test m} (hw : Alt w) :
    bd (bd f) c w = 0 := by
  have he : bd (bd f) c w = ∑ i, ∑ j, diff i (diff j f) c w := by
    rw [bd_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [diff_apply,bd_apply,Finset.sum_sub_distrib]
  have hh : bd (bd f) c w = -bd (bd f) c w := by
    rw [he]
    conv_lhs => rw [Finset.sum_comm]
    simp only [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      diff_skew j i f c hw
  exact (mul_eq_zero.mp (show (2:K) * bd (bd f) c w = 0 by
    rw [two_mul,←eq_neg_iff_add_eq_zero];exact hh)).resolve_left (by decide)

theorem on_faces {f g : Form m} {c : Cell m} {w : Test m} (hw : Alt w)
    (h : ∀ i b, Face b → ∀ u : Test m, Alt u → f (tr i b c) u = g (tr i b c) u) :
    bd f c w = bd g c w := by
  rw [bd_apply,bd_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·)
    (h i hi (.inr rfl) _ (hw.inside i)) (h i lo (.inl rfl) _ (hw.inside i))

def atom (m : ℕ) : Dual m where
  toFun w := w []
  map_zero' := rfl
  map_add' _ _ := rfl

def sign (F : Point m → Point m) (k : ℕ) (c : Cell m) : Prop := 0 < F (ctr c) (idx m k)
noncomputable instance (F : Point m → Point m) (k : ℕ) (c : Cell m) : Decidable (sign F k c) :=
  inferInstanceAs (Decidable (0 < F (ctr c) (idx m k)))

def cochain (F : Point m → Point m) : ℕ → Form m
  | 0 => fun _ => atom m
  | k+1 => bd fun c => if sign F k c then cochain F k c else 0

theorem closed (F : Point m → Point m) (k : ℕ) (c : Cell m) {w : Test m} (hw : Alt w) :
    bd (cochain F k) c w = 0 := by
  cases k with
  | zero => simp [bd_apply,diff_apply,cochain]
  | succ k => exact twice _ _ hw

def gap (F G : Point m → Point m) : ℕ → Form m
  | 0 => 0
  | k+1 => (fun c => if sign F k c then cochain F k c else 0) -
      (fun c => if sign G k c then cochain G k c else 0) -
      bd (fun c => if sign F k c then gap F G k c else 0)

theorem identity (F G : Point m → Point m) (k : ℕ) (c : Cell m) {w : Test m} (hw : Alt w) :
    bd (gap F G k) c w = cochain F k c w - cochain G k c w := by
  cases k with
  | zero => simp [gap,bd_apply,diff_apply,cochain]
  | succ k =>
    rw [gap,bd_sub,bd_sub,Pi.sub_apply,Pi.sub_apply,AddMonoidHom.sub_apply,
      AddMonoidHom.sub_apply,twice _ _ hw,sub_zero]
    rfl

theorem flat (F G : Point m → Point m) (j k : ℕ) (hj : j ≤ k)
    (c : Cell m) (hc : Inside c)
    (h : ∃ q : Prop, ∀ p, InCell p c → (0 < F p (idx m j) ↔ q) ∧ (0 < G p (idx m j) ↔ q))
    {w : Test m} (hw : Alt w) :
    cochain F (k+1) c w = 0 ∧ cochain G (k+1) c w = 0 ∧ gap F G (k+1) c w = 0 := by
  obtain ⟨q,h⟩ := h
  induction k, hj using Nat.le_induction generalizing c w with
  | base =>
    have hs (i : Axis m) (b : Seg → Seg) (hb : Face b) :
        (sign F j (tr i b c) ↔ q) ∧ (sign G j (tr i b c) ↔ q) := by
      apply h
      intro a
      obtain ⟨l,_,r⟩ := part_tr hc (.inl hb) i a
      have hm := ctr_in (hc.cut (.inl hb) i) a
      exact ⟨l.trans hm.1,hm.2.trans r⟩
    have ea (B : Point m → Point m) (f : Form m)
        (hb : ∀ i b, Face b → (sign B j (tr i b c) ↔ q))
        (hz : bd f c w = 0) :
        bd (fun u => if sign B j u then f u else 0) c w = 0 := by
      by_cases hq : q
      · exact (on_faces hw (g:=f) fun i b h _ _ => by rw [ite_eq_left ((hb i b h).mpr hq)]).trans hz
      simp only [bd_apply,diff_apply,ite_eq_right (mt (hb _ hi (.inr rfl)).mp hq),
        ite_eq_right (mt (hb _ lo (.inl rfl)).mp hq),sub_self,Finset.sum_const_zero]
    have hf := ea F (cochain F j) (fun i b hb => (hs i b hb).1) (closed F _ _ hw)
    have hg := ea G (cochain G j) (fun i b hb => (hs i b hb).2) (closed G _ _ hw)
    refine ⟨hf,hg,?_⟩
    obtain ⟨h₁,h₂⟩ : (sign F j c ↔ q) ∧ (sign G j c ↔ q) := h _ (ctr_in hc)
    rw [gap,Pi.sub_apply,Pi.sub_apply,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply]
    by_cases hq : q
    · rw [ite_eq_left (h₁.mpr hq),ite_eq_left (h₂.mpr hq),
        on_faces hw (f:=fun c => if sign F j c then gap F G j c else 0) (c:=c) (g:=gap F G j) (fun i b hb _ _ => by rw [ite_eq_left ((hs i b hb).1.mpr hq)]),
        identity _ _ _ _ hw,sub_self]
    rw [ite_eq_right (mt h₁.mp hq),ite_eq_right (mt h₂.mp hq),
      on_faces hw (f:=fun c => if sign F j c then gap F G j c else 0) (c:=c) (g:=0) (fun i b hb _ _ => by rw [ite_eq_right (mt (hs i b hb).1.mp hq)];rfl)]
    simp [bd_apply,diff_apply]
  | succ k _ ih =>
    have ha (i : Axis m) (b : Seg → Seg) (hb : Face b) :=
      ih (tr i b c) (hc.cut (.inl hb) i) (hw.inside i) (fun p hp => h p (fun a => by
        obtain ⟨l,_,r⟩ := part_tr hc (.inl hb) i a
        exact ⟨l.trans (hp a).1,(hp a).2.trans r⟩))
    have ea (f : Form m) (B : Point m → Point m)
        (hb : ∀ i b, Face b → f (tr i b c) (ins i w) = 0) :
        bd (fun u => if sign B (k+1) u then f u else 0) c w = 0 := by
      rw [bd_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [diff_apply]
      split_ifs <;> simp [hb i hi (.inr rfl),hb i lo (.inl rfl)]
    have hf : cochain F (k+2) c w = 0 :=
      ea (cochain F (k+1)) F (fun i b hb => (ha i b hb).1)
    have hg : cochain G (k+2) c w = 0 :=
      ea (cochain G (k+1)) G (fun i b hb => (ha i b hb).2.1)
    have hh := ea (gap F G (k+1)) F (fun i b hb => (ha i b hb).2.2)
    obtain ⟨hf',hg',_⟩ := ih c hc hw h
    refine ⟨hf,hg,?_⟩
    rw [gap,Pi.sub_apply,Pi.sub_apply,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,hh]
    split_ifs <;> simp [hf',hg']

end
end MF31.Cube.Ternary
