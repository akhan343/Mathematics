module

public import FR11.GeneralVariance

/-!
# Sharp upper bounds for the bilinear margin in odd dimension
-/

@[expose] public section
noncomputable section

open Matrix
namespace FR11.RealStability.Middle

variable {d m : ℕ}

def pair (i j : Fin d) (u v : ℝ) : Fin d → ℝ := Pi.single i u + Pi.single j v

theorem pair_cone (U : unitaryGroup (Fin d) ℝ) (i j : Fin d)
    {u v : ℝ} (h : u*v ≤ 0) :
    rotate U (pair i j u v) ∈ differenceCone ℝ d := by
  have hd : diagonal (pair i j u v) =
      Matrix.single i i u + Matrix.single j j v := by
    rw [← diagonal_single,← diagonal_single,diagonal_add]
    rfl
  obtain ⟨x,y,he⟩ := Three.two_entries (𝕜 := ℝ) i j h
  rw [rotate,hd.trans he,Unitary.conjStarAlgAut_apply,mul_sub,sub_mul]
  refine ⟨U *ᵥ x,U *ᵥ y,?_⟩
  simp only [lift,mul_vecMulVec,vecMulVec_mul,star_eq_conjTranspose,star_mulVec]

theorem pair_trace (U : unitaryGroup (Fin d) ℝ) (i j : Fin d) (u v : ℝ) :
    trace (rotate U (pair i j u v)) = u+v := by
  rw [rotate,Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,
    one_mul,trace_diagonal]
  simp [pair,Pi.single_apply,Finset.sum_add_distrib]

theorem pair_inner (f : Fin d → ℝ) (i j : Fin d) (u v : ℝ) :
    (∑ k, f k * pair i j u v k) = f i * u + f j * v := by
  simp [pair,Pi.single_apply,mul_add,mul_ite,Finset.sum_add_distrib]

theorem pair_frob (U : unitaryGroup (Fin d) ℝ) {i j : Fin d} (hne : i ≠ j) (u v : ℝ) :
    frob (rotate U (pair i j u v)) = u^2 + v^2 := by
  rw [frob,rotate_trace,pair_inner]
  simp [pair,hne,Ne.symm hne,sq]

theorem pair_constraint {A : Family ℝ d m} (ha : ∀ i, (A i).IsHermitian)
    (hc : Contractive A) {g : ℝ} (hs : BilinearGain A g)
    {X : Mat d} (hx : X.IsHermitian) (hk : linearMeasurement A X = 0)
    {i j : Fin d} (he : i ≠ j) {u v : ℝ} (h : u*v ≤ 0) :
    g*(u-v)^2 + 2*(hx.eigenvalues i * u + hx.eigenvalues j * v) - (u^2+v^2) ≤
      ∑ k, hx.eigenvalues k ^2 := by
  let f := hx.eigenvalues
  let U := hx.eigenvectorUnitary
  let H := rotate U (pair i j u v)
  have hX : X = rotate U f := spectral X hx
  have hcone : H ∈ differenceCone ℝ d := pair_cone U i j h
  have hh := differenceCone_hermitian hcone
  have h1 : frob H = u^2+v^2 := pair_frob U he u v
  have h2 : trace (X * H) = f i * u + f j * v := by
    rw [hX,rotate_trace,pair_inner]
  have h3 : frob X = ∑ k, f k^2 := by
    rw [frob,hX,rotate_trace]
    simp only [sq]
  have h4 := hc (X - (1:ℝ) • H) (hx.sub (hh.smul (IsSelfAdjoint.all _)))
  rw [energy_sub hk,frob_sub,h1,h2,h3] at h4
  have h5 := (bilinear_iff ha g).mp hs H hcone
  rw [h1,pair_trace] at h5
  change g*(u-v)^2 + 2*(f i * u + f j * v) - (u^2+v^2) ≤ ∑ k, f k^2
  linear_combination h4 + h5

theorem algebra {a b W S g : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) (he : b < a) (hw : 2 ≤ W)
    (hu : 4*S ≤ W*(a-b)^2 + 2*(a+b)^2)
    (h : ∀ u v, u*v ≤ 0 → g*(u-v)^2+2*(a*u+b*v)-(u^2+v^2) ≤ S) :
    g ≤ 1/2 - 1/W := by
  let u := (a+b)/2 + W*(a-b)/4
  let v := (a+b)/2 - W*(a-b)/4
  have hp : 0 ≤ u := by
    unfold u
    nlinarith
  have hn : v ≤ 0 := by
    unfold v
    nlinarith
  have hh := h _ _ (mul_nonpos_of_nonneg_of_nonpos hp hn)
  have hw' : 0 < W := by linarith
  field_simp
  apply (mul_le_mul_iff_right₀ (show 0 < W*(a-b)^2 from
    mul_pos hw' (sq_pos_of_pos (sub_pos.mpr he)))).mp
  unfold u v at hh
  linear_combination 8*hh + 2*hu

def threshold (d : ℕ) : ℝ := 1/2-1/((d:ℝ)-1/((d:ℝ)-2))

theorem upper_two (hd : 3 ≤ d) (ho : d % 2 = 1) (hm : m+1 < ambient d)
    {g : ℝ} (hg : Attainable d m g) : g ≤ threshold d := by
  obtain ⟨A,ha,hc,hs⟩ := hg
  obtain ⟨X,hx,hn,hk,h1,h2⟩ := unrestricted A (by omega) hm
  obtain ⟨i,j,hi,hj⟩ := indices (by omega) hx
  obtain ⟨ht,ht'⟩ := rayleigh hx i j hi hj
  have he := (ht'.mp h2).antisymm (ht.mp h1)
  obtain ⟨hne,hu,hv,hij,hb,_⟩ := middle_data hd ho (mt hx.eigenvalues_eq_zero_iff.mp hn)
    hi hj (hx.trace_eq_sum_eigenvalues.symm.trans he)
  apply algebra hu hv hij _ hb
  · intro u v h
    exact pair_constraint ha hc hs hx hk hne h
  · have hp : (3:ℝ) ≤ d := by exact_mod_cast hd
    have hh : 1/((d:ℝ)-2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith

theorem upper_three (hd : 3 ≤ d) (ho : d % 2 = 1) (hm : m+2 < ambient d)
    {g : ℝ} (hg : Attainable d m g) : g ≤ 1/2-1/((d:ℝ)-1) := by
  obtain ⟨A,ha,hc,hs⟩ := hg
  obtain ⟨X,hx,hn,hk,h1,h2,hz⟩ := traceless_kernel A (by omega) hm
  obtain ⟨i,j,hi,hj⟩ := indices (by omega) hx
  obtain ⟨ht,ht'⟩ := rayleigh hx i j hi hj
  have he := (ht'.mp h2).antisymm (ht.mp h1)
  obtain ⟨hne,hu,hv,hij,_,hb⟩ := middle_data hd ho (mt hx.eigenvalues_eq_zero_iff.mp hn)
    hi hj (hx.trace_eq_sum_eigenvalues.symm.trans he)
  have h0 := hb (he.symm.trans hz)
  have hp : (3:ℝ) ≤ d := by exact_mod_cast hd
  exact algebra hu hv hij (by linarith) (h0.trans (le_add_of_nonneg_right (by positivity)))
    (fun _ _ h => pair_constraint ha hc hs hx hk hne h)

end FR11.RealStability.Middle
