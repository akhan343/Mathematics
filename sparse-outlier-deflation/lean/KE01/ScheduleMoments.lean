import KE01.StackSampler
import KE01.Tail

/-! Joint size charge of both compressed blocks on a finite stopped history.
The column law may depend on the entire row history. -/

noncomputable section
open Matrix Finset KE01.Stack
namespace KE01.Schedule

variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ] {n k : ℕ}
variable {X Y L K E H : Mat n} {u v b D f ρ : ℝ} {w z : Ω → Vec n}

/-- The shared column dimension is charged twice, once in each block. -/
def pairSize (S : Finset (Fin n × Fin n)) (r s c : Fin n → Bool) :=
  1 + selected r + selected s + 2*selected c + kept S r c + kept S s c

theorem row_moment (p : History Ω) (r : Ω → Fin n → Bool) (hX : X = L + E)
    (hrank : L.rank ≤ 3*k) (hE : SqBound E b) (hv : 0 < v) (hD : 0 ≤ D)
    (hr : ∀ i, p.avg (fun h => bit (r h i)) ≤ D * score X v i + f) :
    p.avg (fun h => (selected (r h):ℝ)) ≤ D * (3*k + n*(b/v)) + n*f := by
  refine (row_count p r hX hv hD hr).trans ?_
  have ht := sum_le_sum (s := univ) (fun i _ => hE.row i)
  rw [sum_const, card_fin, nsmul_eq_mul] at ht
  rw [← mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (by exact_mod_cast hrank) (div_le_div_of_nonneg_right ht hv.le)) hD) le_rfl

theorem column_moment (p : History Ω) (q : Ω → History Λ) (c : Ω → Λ → Fin n → Bool)
    (hX : X = L + E) (hY : Y = K + H) (hk : L.rank + K.rank ≤ 3*k)
    (hb : 0 ≤ b) (hE : SqBound E b) (hH : SqBound H b)
    (hw : ∀ i, p.avg (fun a => (w a i)^2) ≤ 1)
    (hz : ∀ i, p.avg (fun a => (z a i)^2) ≤ 1)
    (hu : 0 < u) (hD : 0 ≤ D) (hf : 0 ≤ f)
    (hc : ∀ h i, (q h).avg (fun t => bit (c h t i)) ≤
      D * score (paired X Y (w h) (z h))ᵀ u i + f) :
    p.avg (fun h => (q h).avg fun t => (selected (c h t):ℝ)) ≤
      D * (3*k + n*(2*b/u)) + n*f := by
  obtain ⟨P,hP,hPL,hPK,hpm⟩ := joint_range Lᵀ Kᵀ
  rw [rank_transpose, rank_transpose] at hpm
  let x := fun i : Fin n => (Pi.single i 1 : Vec n) - P *ᵥ Pi.single i 1
  let d := fun h i => len2 (paired E H (w h) (z h) *ᵥ x i)/u
  have ht (i : Fin n) : p.avg (fun h => d h i) ≤ 2*b/u := by
    have hxi : len2 (x i) ≤ 1 := by
      refine (hP.complement _).trans ?_
      simp [len2, dotProduct, Pi.single_apply]
    have h := paired_tail p hw hz (x i)
      ((hE _).trans (mul_le_of_le_one_right hb hxi))
      ((hH _).trans (mul_le_of_le_one_right hb hxi))
    refine le_trans ?_ (div_le_div_of_nonneg_right h hu.le)
    simp only [d, History.avg, ← mul_div_assoc, Finset.sum_div, le_refl]
  have hs (h : Ω) (i : Fin n) : score (paired X Y (w h) (z h))ᵀ u i ≤ P i i + d h i := by
    have hM : (paired X Y (w h) (z h))ᵀ =
        (paired L K (w h) (z h))ᵀ + (paired E H (w h) (z h))ᵀ := by
      rw [hX, hY, paired_add, transpose_add]
    have he := score_projection hu hP (paired_projection hP hPL hPK _ _) hM i
    rw [transpose_transpose] at he
    exact he
  simp only [selected_eq, History.exchange]
  calc
    _ ≤ ∑ i, (D * (P i i + 2*b/u) + f) := by
      refine sum_le_sum fun i _ => ?_
      refine (p.mono (fun h => (hc h i).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hs h i) hD) le_rfl))).trans ?_
      rw [History.add, History.scale, History.add]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (p.const (hP.range_diag i).1) (ht i)) hD) (p.const hf)
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib, sum_const, sum_const,
        card_fin, nsmul_eq_mul, nsmul_eq_mul]
      have htr : P.trace ≤ 3*(k:ℝ) := hpm.trans (by exact_mod_cast hk)
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add htr le_rfl) hD) le_rfl

private theorem dim_aux {n N k y : ℝ}
    (hn : 0 ≤ n) (hN : n ≤ N) (hk : 1 ≤ k) (hD : 1 ≤ D) (hρ : 0 < ρ)
    (hy : y ≤ 8/ρ) :
    D * (3*k + n*y) + n*(D/ρ) ≤ 9 * (D^2 * (N/ρ + k^2)) := by
  have hD' : D ≤ D^2 := by nlinarith
  have hk' : k ≤ k^2 := by nlinarith
  have hd : 0 ≤ D := by linarith
  have h₀ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hn) hd
  have h₁ := mul_le_mul hD' hk' (by linarith) (sq_nonneg _)
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul hD' hN hn (sq_nonneg _)) hρ.le
  simp only [div_eq_mul_inv] at *
  linarith only [h₀,h₁,h₂,mul_nonneg (sq_nonneg D) (sq_nonneg k)]

private theorem entry_aux {N k x y : ℝ}
    (hN : 0 ≤ N) (hD : 1 ≤ D) (hρ : 0 < ρ) (hx : x ≤ 4/ρ) (hy : y ≤ 8/ρ) :
    9*D*D*k^2 + ((D*x+D/ρ)*D + (D*y+D/ρ))*N ≤
      14 * (D^2 * (N/ρ + k^2)) := by
  have hd : 0 ≤ D := by linarith
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hd) hd) hN
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hd) hN
  have h₃ := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (show D ≤ D^2 by nlinarith) hρ.le) hN
  simp only [div_eq_mul_inv] at *
  linarith only [h₁,h₂,h₃,mul_nonneg (sq_nonneg D) (sq_nonneg k)]

/-- A common envelope for the three sampling coefficients. A term D/ρ
absorbs the additive probability floor. -/
theorem pair_moment (S : Finset (Fin n × Fin n)) (p : History Ω) (q : Ω → History Λ)
    (r s : Ω → Fin n → Bool) (c : Ω → Λ → Fin n → Bool)
    (hX : X = L + E) (hY : Y = K + H) (hrank : L.rank + K.rank ≤ 3*k)
    (hb : 0 ≤ b) (hE : SqBound E b) (hH : SqBound H b)
    (hw : ∀ i, p.avg (fun a => (w a i)^2) ≤ 1)
    (hz : ∀ i, p.avg (fun a => (z a i)^2) ≤ 1)
    {v' : ℝ} (hu : 0 < u) (hv : 0 < v) (hv' : 0 < v')
    (hD : 1 ≤ D) (hρ : 0 < ρ) (hN : n ≤ S.card) (hk : 1 ≤ k)
    (bu : b/u ≤ 4/ρ) (bv : b/v ≤ 4/ρ) (bv' : b/v' ≤ 4/ρ)
    (hr : ∀ i, p.avg (fun h => bit (r h i)) ≤ D * score X v i + D/ρ)
    (hs : ∀ i, p.avg (fun h => bit (s h i)) ≤ D * score Y v' i + D/ρ)
    (hc : ∀ h i, (q h).avg (fun t => bit (c h t i)) ≤
      D * score (paired X Y (w h) (z h))ᵀ u i + D/ρ) :
    p.avg (fun h => (q h).avg fun t => (pairSize S (r h) (s h) (c h t):ℝ)) ≤
      65 * (D^2 * (S.card/ρ + (k:ℝ)^2)) := by
  let M := D^2 * (S.card/ρ + (k:ℝ)^2)
  have hd : 0 ≤ D := by linarith
  have hf : 0 ≤ D/ρ := by positivity
  have hN' : (n:ℝ) ≤ S.card := by exact_mod_cast hN
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD)
    (le_add_of_nonneg_of_le (by positivity) (one_le_pow₀ hk'))
  have hrow (r : Ω → Fin n → Bool) {X L E : Mat n} (hX : X = L + E)
      (hrk : L.rank ≤ 3*k) (hE : SqBound E b) {a : ℝ} (ha : 0 < a) (ba : b/a ≤ 4/ρ)
      (hr : ∀ i, p.avg (fun h => bit (r h i)) ≤ D * score X a i + D/ρ) :
      p.avg (fun h => (q h).avg fun _ => (selected (r h):ℝ)) ≤ 9*M :=
    (p.mono (fun h => (q h).const (Nat.cast_nonneg (selected (r h))))).trans
      ((row_moment p r hX hrk hE ha hd hr).trans
        (dim_aux (by positivity) hN' hk' hD hρ
          (ba.trans (div_le_div_of_nonneg_right (by norm_num) hρ.le))))
  have hr₁ := hrow r hX (by omega) hE hv bv hr
  have hr₂ := hrow s hY (by omega) hH hv' bv' hs
  have hu' : 2*b/u ≤ 8/ρ := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left bu (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hc' := (column_moment p q c hX hY hrank hb hE hH hw hz hu hd hf hc).trans
    (dim_aux (by positivity) hN' hk' hD hρ hu')
  have hentry (r : Ω → Fin n → Bool) (Z : Mat n) (hZ : Z = X ∨ Z = Y)
      {a : ℝ} (ha : 0 < a) (ba : b/a ≤ 4/ρ)
      (hr : ∀ i, p.avg (fun h => bit (r h i)) ≤ D * score Z a i + D/ρ) :
      p.avg (fun h => (q h).avg fun t => (kept S (r h) (c h t):ℝ)) ≤ 14*M :=
    (paired_support S p q r c hX hY hZ hrank hb hE hH (transpose_bound hE)
      (transpose_bound hH) hw hz hu ha hd hf hd hf hr hc).trans
      (entry_aux (by positivity) hD hρ ba hu')
  have he₁ := hentry r X (Or.inl rfl) hv bv hr
  have he₂ := hentry s Y (Or.inr rfl) hv' bv' hs
  have h₁ : p.avg (fun h => (q h).avg fun _ => (1:ℝ)) ≤ 1 :=
    (p.mono (fun h => (q h).const zero_le_one)).trans (p.const zero_le_one)
  unfold pairSize
  push_cast
  simp only [History.add, History.scale]
  change _ ≤ 65*M
  change _ ≤ 9*M at hc'
  linarith only [h₁,hM,hr₁,hr₂,hc',he₁,he₂]

end KE01.Schedule
