module
public import FR11.HopfCoordinates

/-!
# Independent input pairs

Two coefficients of a quaternionic row can be solved from its two values.
A vanishing Hopf polarization takes at most five free real parameters for
the values. A vanishing scalar polarization takes at most seven.
-/

@[expose] public section
noncomputable section
namespace FR11.Hopf.Generic
open Four

variable {n : ℕ} {K : Subfield ℝ} {X Y a : Vec n} {j l : Fin n}

def residual (X Y : Vec n) (j : Fin n) : Vec n := fun i => Y i - X i*Y j

theorem residual_eval (a X Y : Vec n) (j : Fin n) :
    eval a (residual X Y j) = eval a Y - eval a X * Y j := by
  simp only [eval,residual,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]

theorem recover {X : Vec n} (hi : X j ≠ 0) (hv : Known K (X j))
    (he : Known K (eval a X)) (hs : ∀ i, i ≠ j → Known K (a i * X i)) :
    Known K (a j) := by
  rw [eval,← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at he
  have hh : Known K (∑ i ∈ Finset.univ.erase j, a i * X i) :=
    Known.sum (fun i hi => hs i (Finset.mem_erase.mp hi).1)
  have hm := he.sub hh
  rw [add_sub_cancel_left] at hm
  simpa only [mul_inv_cancel_right₀ hi] using hm.mul hv.inv

theorem recover_single (hx : X j = 1) (hX : All K X)
    (he : Known K (eval a X)) (hs : ∀ i, i ≠ j → Known K (a i)) : All K a := by
  intro i
  by_cases hi : i = j
  · subst i
    exact recover (by rw [hx]; exact one_ne_zero) (hX j) he
      (fun i h => (hs i h).mul (hX i))
  exact hs _ hi

theorem recover_pair (hx : X j = 1) (hl : residual X Y j l ≠ 0)
    (hX : All K X) (hY : All K Y)
    (he : Known K (eval a X)) (hf : Known K (eval a Y))
    (hs : ∀ i, i ≠ l → i ≠ j → Known K (a i)) : All K a := by
  have hr : All K (residual X Y j) := fun i => (hY i).sub ((hX i).mul (hY j))
  have hc : Known K (eval a (residual X Y j)) := by
    rw [residual_eval]
    exact hf.sub (he.mul (hY j))
  have hal : Known K (a l) := by
    apply recover hl (hr l) hc
    intro i hi
    by_cases hij : i = j
    · subst i
      simpa only [residual,hx,one_mul,sub_self,mul_zero] using Known.zero K
    exact (hs i hi hij).mul (hr i)
  apply recover_single hx hX he
  intro i hi
  by_cases hil : i = l
  · rwa [hil]
  exact hs i hil hi

theorem pay_except_two (a : Vec n) (hl : l ≠ j) :
    Cost ((n-2)*4) (fun K => ∀ i, i ≠ l → i ≠ j → Known K (a i)) := by
  have hp := Cost.gather ((Finset.univ.erase j).erase l) (P := fun i K => Known K (a i))
    (fun _ => pay _)
  have hmem : l ∈ Finset.univ.erase j := by simp [hl]
  simpa [Finset.card_erase_of_mem hmem,Nat.sub_sub,and_imp] using hp

theorem pay_solution {r : ℕ} (hx : X j = 1) (hl : residual X Y j l ≠ 0)
    (hc : Cost r (fun K => base X Y ∈ K → Known K (eval a X) ∧ Known K (eval a Y))) :
    Cost ((n-2)*4 + r) (fun K => All K X → All K Y → All K a) := by
  have hlj : l ≠ j := by intro h; apply hl; simp [residual,h,hx]
  apply ((pay_except_two a hlj).merge hc).map
  rintro K ⟨hK,he⟩ hX hY
  obtain ⟨h₁,h₂⟩ := he (known_base hX hY)
  exact recover_pair hx hl hX hY h₁ h₂ hK

theorem pay_cross {z w : V} (h : cross I z w = 0) :
    Cost 5 (fun K => Known K z ∧ Known K w) := by
  by_cases hz : z = 0
  · subst z
    exact ((pay w).increase (by decide : 4 ≤ 5)).map (fun k h' => ⟨Known.zero k,h'⟩)
  obtain ⟨a,rfl⟩ := (i_axis.cross_iff hz).mp h
  exact ((pay z).merge (Cost.one a)).map
    (fun k h' => ⟨h'.1,((Known.axis k).mul h'.1).scale h'.2⟩)

theorem pay_dot {z w : V} {b : ℝ} (h : dot z w + b = 0) :
    Cost 7 (fun K => b ∈ K → Known K z ∧ Known K w) := by
  by_cases hz : z = 0
  · subst z
    exact ((pay w).increase (by decide : 4 ≤ 7)).map (fun k h' _ => ⟨Known.zero k,h'⟩)
  let q := z⁻¹*w
  have he : z*q = w := mul_inv_cancel_left₀ hz w
  have hq : q.re = -b / Quaternion.normSq z := by
    rw [eq_div_iff (Quaternion.normSq_ne_zero.mpr hz),mul_comm]
    unfold dot at h
    rw [← he,← mul_assoc,Quaternion.star_mul_self,Quaternion.coe_mul_eq_smul,
      Quaternion.re_smul,smul_eq_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  have h₃ := (Cost.one q.imI).merge ((Cost.one q.imJ).merge (Cost.one q.imK))
  apply ((pay z).merge h₃).map
  rintro K ⟨hK,hK'⟩ hb
  have hq' : Known K q := ⟨by rw [hq]; exact K.div_mem (K.neg_mem hb) hK.normSq, hK'⟩
  exact ⟨hK,he ▸ hK.mul hq'⟩

theorem pay_block_row (hx : X j = 1) (hl : residual X Y j l ≠ 0)
    (h : cross I (eval a X) (eval a Y) = 0) :
    Cost ((n-2)*4+5) (fun K => All K X → All K Y → All K a) :=
  pay_solution hx hl ((pay_cross h).map (fun _ h' _ => h'))

theorem pay_scalar_row (hx : X j = 1) (hl : residual X Y j l ≠ 0)
    (h : scalar a X Y = 0) :
    Cost ((n-2)*4+7) (fun K => All K X → All K Y → All K a) :=
  pay_solution hx hl (pay_dot h)

theorem pay_independent {k r : ℕ} (A : Fin k → Vec n) (D : Fin r → Vec n)
    (hx : X j = 1) (hl : residual X Y j l ≠ 0)
    {s : Fin n} {t : Fin 4} (hy : System.coord (Y s) t = 1)
    (hb : ∀ i, cross I (eval (A i) X) (eval (A i) Y) = 0)
    (hd : ∀ i, scalar (D i) X Y = 0) :
    Cost ((n-1)*4 + ((n-1)*4+3) + (k*((n-2)*4+5) + r*((n-2)*4+7)))
      (fun K => (∀ i, All K (A i)) ∧ ∀ i, All K (D i)) := by
  have h₁ := Cost.allFin (P := fun i K => All K X → All K Y → All K (A i))
    (fun i => pay_block_row hx hl (hb i))
  have h₂ := Cost.allFin (P := fun i K => All K X → All K Y → All K (D i))
    (fun i => pay_scalar_row hx hl (hd i))
  apply (((pay_fixed hx).merge (pay_scalar_fixed hy)).merge (h₁.merge h₂)).map
  rintro K ⟨⟨hX,hY⟩,hA,hD⟩
  exact ⟨fun i => hA i hX hY,fun i => hD i hX hY⟩

end FR11.Hopf.Generic
