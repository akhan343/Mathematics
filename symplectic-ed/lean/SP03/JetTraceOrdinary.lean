module
public import SP03.JetTraceSolve
public import SP03.JetFrameCubeTerms

/-! The scaled quadratic and quartic corrections through the fourth
ordinary coefficient. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix Jet HahnSeries
set_option maxHeartbeats 3200000

theorem Tri.remainder {x : F} {a b c : ℂ} (h : Tri x a b c)
    (q : ℚ) (u : q < 3) :
    (x - (single 0 a + single 1 b + single 2 c)).coeff q = 0 := by
  rw [coeff_sub,coeff_add,coeff_add]
  by_cases p : q=0
  · simp [p,h.over.2]
  by_cases v : q=1
  · simp [v,h.one]
  by_cases w : q=2
  · simp [w,h.two]
  have z : x.coeff q=0 := by
    rcases lt_or_ge q 0 with l|l
    · exact h.over.1 q l
    by_contra ne
    have k := turn_coeff x q
    rw [h.fixed] at k
    obtain ⟨n,rfl⟩ := (phase_one_iff q).mp
      (mul_right_cancel₀ ne (k.symm.trans (one_mul _).symm))
    norm_cast at l u p v w
    omega
  simp [p,v,w,z]

theorem ordinary_scalar (x y z w t l j b n r μ : ℂ) {g h : F}
    (a : Tri g l j b) (e : OverCoeff n h) (c : turn h=h) (q : ℚ) (u : q < 5) :
    let ρ := DiagPole.cst r + parameter * DiagPole.cst μ
    (DiagPole.cst x + parameter*DiagPole.cst y + parameter^2*DiagPole.cst z +
      parameter^3*DiagPole.cst w + parameter^4*DiagPole.cst t +
      ρ*parameter^2*g + ρ^2*parameter^4*h -
      (DiagPole.cst x + parameter*DiagPole.cst y + parameter^2*DiagPole.cst (z+r*l) +
        parameter^3*DiagPole.cst (w+r*j+μ*l) +
        parameter^4*DiagPole.cst (t+(r*b+μ*j)+r^2*n))).coeff q = 0 := by
  intro ρ
  have p : Tri ρ r μ 0 := by
    simpa only [zero_mul,one_mul,mul_zero,add_zero,zero_add] using
      (Tri.const r).add (Tri.param.mul (Tri.const μ))
  have v : Tri (ρ*g) (r*l) (r*j+μ*l) (r*b+μ*j) := by
    convert p.mul a using 1 <;> ring
  have z₂ : parameter^2 = single (2:ℚ) (1:ℂ) := by
    rw [sq,parameter,single_mul_single,one_add_one_eq_two,one_mul]
  have z₄ : parameter^4 = single (4:ℚ) (1:ℂ) := by
    rw [show (4:ℕ)=2+2 by decide,pow_add,z₂,single_mul_single,one_mul,
      show (2:ℚ)+2=4 by norm_num]
  have k₂ : (parameter^2 * (ρ*g - (DiagPole.cst (r*l) +
      parameter*DiagPole.cst (r*j+μ*l) + parameter^2*DiagPole.cst (r*b+μ*j)))).coeff q = 0 := by
    have o (d : ℂ) : parameter * DiagPole.cst d = single (1:ℚ) d := by
      change single (1:ℚ) (1:ℂ) * single 0 d = _
      rw [single_mul_single,add_zero,one_mul]
    rw [o,z₂,coeff_single_mul]
    change 1 * (ρ*g - (single 0 (r*l) + single 1 (r*j+μ*l) +
      single (2:ℚ) (1:ℂ) * single 0 (r*b+μ*j))).coeff (q-2) = 0
    rw [single_mul_single,add_zero,one_mul,one_mul]
    exact v.remainder _ (by linarith)
  have k₄ : (parameter^4 * (ρ^2*h - DiagPole.cst (r^2*n))).coeff q = 0 := by
    have s : OverCoeff (r^2*n) (ρ^2*h) := by rw [sq,sq]; exact (p.over.mul p.over).mul e
    have o : turn (ρ^2*h) = ρ^2*h := by rw [map_mul,map_pow,p.fixed,c]
    rw [z₄,coeff_single_mul,one_mul]
    exact coeff_diff_zero s o _ (by linarith)
  convert (show (_ + _ : F).coeff q = 0 from (coeff_add.trans
    (congrArg₂ (· + ·) k₂ k₄)).trans (add_zero 0)) using 2
  simp only [map_add]
  ring

theorem ordinary_before (P T V W Y : M ℂ) {G H : M F} {L J Q N : M ℂ} (r μ : ℂ)
    (a : ∀ i j, TriB (G i j) (L i j) (J i j) (Q i j))
    (b : OverM N H) (c : FixedM H) :
    let ρ := DiagPole.cst r + parameter * DiagPole.cst μ
    low 5 (join ((tSweep P T V W Y + (ρ*parameter^2) • G + (ρ^2*parameter^4) • H) -
      tSweep P T (V+r • L) (W+r • J+μ • L) (Y+(r • Q+μ • J)+r^2 • N))) := by
  intro ρ i j q u
  let i₀ := place i
  let j₀ := place j
  let i₁ := lane i
  let j₁ := lane j
  have v : turn (H i₀ j₀ i₁ j₁) = H i₀ j₀ i₁ j₁ :=
    congrArg (fun Z : B F => Z i₁ j₁) (c i₀ j₀)
  exact ordinary_scalar (P i₀ j₀ i₁ j₁) (T i₀ j₀ i₁ j₁) (V i₀ j₀ i₁ j₁)
    (W i₀ j₀ i₁ j₁) (Y i₀ j₀ i₁ j₁) _ _ _ _ r μ (a i₀ j₀ i₁ j₁) (b i₀ j₀ i₁ j₁) v q u

#print axioms ordinary_before
end SP03.Series.JetFrame
end
