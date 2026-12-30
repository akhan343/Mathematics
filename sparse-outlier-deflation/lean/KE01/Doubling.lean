import KE01.RefineKernel

/-! # A doubled Chebyshev solve with an inexact, possibly nonlinear callback -/
noncomputable section
open Matrix Finset
namespace KE01.Doubling
open Power Refine
variable {n i m : ℕ} {a b δ : ℝ} {G Z R : Mat n}

def shift (a b : ℝ) : ℕ → ℝ
  | 0 => (b+a)/(b-a)
  | i+1 => 2*(shift a b i)^2-1

def weight (a b : ℝ) (i : ℕ) := 2*(shift a b i)^2 / shift a b (i+1)

theorem double_value (a b x : ℝ) (m : ℕ) :
    value a b (2*m) x = 2*(value a b m x)^2-1 := by
  simp only [value,Nat.cast_mul,Nat.cast_ofNat,Polynomial.Chebyshev.T_mul,
    Polynomial.Chebyshev.T_two,Polynomial.eval_comp,Polynomial.eval_sub,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat,
    Polynomial.eval_one]

theorem shift_eq (a b : ℝ) (i : ℕ) : shift a b i = den a b (2^i) := by
  induction i with
  | zero => simp [shift,den,w]
  | succ i ih =>
    rw [shift,ih,pow_succ' 2 i]
    unfold den
    rw [double_value]

theorem shift_one (ha : 0 < a) (hab : a < b) (i : ℕ) : 1 ≤ shift a b i := by
  induction i with
  | zero => rw [shift,le_div_iff₀ (by linarith)]; linarith
  | succ i ih => rw [shift]; nlinarith

theorem weight_range (ha : 0 < a) (hab : a < b) (i : ℕ) :
    0 ≤ weight a b i ∧ weight a b i ≤ 2 := by
  have hs := shift_one ha hab i
  have hd := zero_lt_one.trans_le (shift_one ha hab (i+1))
  rw [weight]
  constructor
  · positivity
  · rw [div_le_iff₀ hd,shift]
    nlinarith

theorem residual_double (ha : 0 < a) (hab : a < b) (x : ℝ) (i : ℕ) :
    residual a b (2^(i+1)) x =
      (1-weight a b i) + weight a b i * (residual a b (2^i) x)^2 := by
  simp only [Refine.residual,ite_eq_right hab.ne,← shift_eq,weight]
  rw [pow_succ' 2 i,double_value]
  have h := zero_lt_one.trans_le (shift_one ha hab i)
  have h' := zero_lt_one.trans_le (shift_one ha hab (i+1))
  field_simp
  rw [show shift a b (i+1) = 2*(shift a b i)^2-1 from rfl]
  ring


def solve (g q : Vec n → Work (Vec n)) (a b : ℝ) : ℕ → Vec n → Work (Vec n)
  | 0,y =>
    let v := q y
    ⟨(2/(b+a)) • v.val,v.ops+n+3⟩
  | i+1,y =>
    let x := solve g q a b i y
    let z := g x.val
    let t := solve g q a b i (y-z.val)
    ⟨weight a b i • (x.val+t.val), x.ops+z.ops+t.ops+3*n+3*i+12⟩

def en (G : Mat n) (x : Vec n) := x ⬝ᵥ (G *ᵥ x)

theorem en_nn (hg : G.PosDef) (x : Vec n) : 0 ≤ en G x :=
  by simpa only [star_trivial,en] using hg.posSemidef.dotProduct_mulVec_nonneg x

theorem en_le (hg : G.PosDef) (x y : Vec n) :
    en G (x+y) ≤ 2*en G x + 2*en G y := by
  have h := en_nn hg (x-y)
  simp only [en,mulVec_sub,sub_dotProduct,dotProduct_sub,mulVec_add,add_dotProduct,
    dotProduct_add] at h ⊢
  linarith

theorem en_scale (t : ℝ) (x : Vec n) : en G (t • x) = t^2 * en G x := by
  simp only [en,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

def err (g q : Vec n → Work (Vec n)) (G : Mat n) (a b : ℝ) (i : ℕ) (x : Vec n) :=
  x - (solve g q a b i (G *ᵥ x)).val

theorem err_step {g : Vec n → Work (Vec n)} (h : ∀ x, (g x).val = G *ᵥ x)
    (q : Vec n → Work (Vec n)) (a b : ℝ) (i : ℕ) (x : Vec n) :
    err g q G a b (i+1) x =
    (1-weight a b i) • x + weight a b i • err g q G a b i (err g q G a b i x) := by
  unfold err
  rw [solve]
  dsimp only
  rw [h,mulVec_sub,smul_sub,smul_sub,sub_smul,one_smul,smul_add]
  abel

def ideal (G Z : Mat n) (a b : ℝ) : ℕ → Vec n → Vec n
  | 0,x => x - (2/(b+a)) • (Z *ᵥ (G *ᵥ x))
  | i+1,x =>
    (1-weight a b i) • x + weight a b i • ideal G Z a b i (ideal G Z a b i x)

theorem ideal_sub (x y : Vec n) (i : ℕ) :
    ideal G Z a b i (x-y) = ideal G Z a b i x - ideal G Z a b i y := by
  induction i generalizing x y with
  | zero => simp only [ideal,mulVec_sub,smul_sub]; abel
  | succ i ih => simp only [ideal,ih,smul_sub]; abel

theorem ideal_coord (he : G = Rᵀ * R) (hp : (R * Z * Rᵀ).PosDef) (ha : 0 < a)
    (hab : a < b) (j : Fin n) (x : Vec n) (i : ℕ) :
    coord hp j (ideal G Z a b i x) =
      Refine.residual a b (2^i) (hp.isHermitian.eigenvalues j) * coord hp j x := by
  induction i generalizing x with
  | zero =>
    have hz : coord hp j (Z *ᵥ (G *ᵥ x)) =
        hp.isHermitian.eigenvalues j * coord hp j x := by
      unfold coord
      rw [← coeff_apply,← mulVec_mulVec, ← mulVec_mulVec,mulVec_mulVec x Rᵀ,←he]
    simp only [ideal,coord,coeff,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,mul_zero,sub_zero,Refine.residual,ite_eq_right hab.ne,
      pow_zero,den,value_one,w] at hz ⊢
    rw [hz]
    have hb : 0 < b+a := by linarith
    have hc : 0 < b-a := by linarith
    field_simp
  | succ i ih =>
    rw [ideal,residual_double ha hab]
    have heq (y z : Vec n) (c d : ℝ) :
        coord hp j (c • y + d • z) = c*coord hp j y + d*coord hp j z := by
      simp [coord,coeff,mulVec_add,mulVec_smul]
    rw [heq,ih,ih]
    ring

theorem en_coeff (he : G = Rᵀ * R) (hp : (R * Z * Rᵀ).PosDef) (x : Vec n) :
    en G x = ∑ j, (coord hp j x)^2 := by
  rw [en,he,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  exact (coeff_len hp (R *ᵥ x)).symm

theorem ideal_bound (hg : G.PosDef) (hz : Z.PosDef) (ha : 0 < a) (hab : a < b)
    (h : Interval G Z a b) (i : ℕ) (x : Vec n) {d : ℝ}
    (hd : ∀ t, a ≤ t → t ≤ b → |Refine.residual a b (2^i) t| ≤ d) :
    en G (ideal G Z a b i x) ≤ d^2 * en G x := by
  obtain ⟨R,he,hr⟩ := factor hg
  have hp := transformed_pos hz hr
  rw [en_coeff he hp,en_coeff he hp x,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hEig := eigen_interval hg he hr h hp j
  rw [ideal_coord he hp ha hab,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hd _ hEig.1 hEig.2)).1
    (abs_le.mp (hd _ hEig.1 hEig.2)).2) (by positivity)

theorem ideal_stable (hg : G.PosDef) (hz : Z.PosDef) (ha : 0 < a) (hab : a < b)
    (h : Interval G Z a b) (i : ℕ) (x : Vec n) :
    en G (ideal G Z a b i x) ≤ en G x := by
  refine le_trans (ideal_bound hg hz ha hab h i x (d:=1) ?_) (by simp)
  intro t ha' hb'
  rw [Refine.residual,ite_eq_right hab.ne,abs_mul,←shift_eq]
  have h1 := shift_one ha hab i
  rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h1))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h1)).trans
    (value_le_one hab ha' hb' _)

variable {g q : Vec n → Work (Vec n)}

def Close (G : Mat n) (a b : ℝ) (Z : Mat n) (q : Vec n → Work (Vec n)) (δ : ℝ) : Prop :=
  ∀ x, en G ((2/(b+a)) • (Z *ᵥ (G *ᵥ x) - (q (G *ᵥ x)).val)) ≤ δ * en G x

theorem propagation (hg : G.PosDef) (hz : Z.PosDef) (ha : 0 < a) (hab : a < b)
    (h : Interval G Z a b) (hg' : ∀ x, (g x).val = G *ᵥ x)
    (hd : 0 ≤ δ) (hq : Close G a b Z q δ)
    (i : ℕ) (hi : 64^i * δ ≤ 1) (x : Vec n) :
    en G (err g q G a b i x - ideal G Z a b i x) ≤ (64^i*δ) * en G x := by
  induction i generalizing x with
  | zero =>
    simp only [err,solve,ideal,sub_sub_sub_cancel_left,pow_zero,one_mul]
    simpa only [smul_sub] using hq x
  | succ i ih =>
    let e := err g q G a b i
    let f := ideal G Z a b i
    let d := 64^i*δ
    have h0 : 0 ≤ d := by unfold d; positivity
    have hd' : d ≤ 1 := by rw [pow_succ] at hi; unfold d; linarith
    have ih' (y) : en G (e y - f y) ≤ d * en G y := ih hd' y
    have h1 : en G (e x) ≤ 4 * en G x := by
      have h2 := en_le hg (e x - f x) (f x)
      rw [sub_add_cancel] at h2
      have hx : en G (f x) ≤ en G x := ideal_stable hg hz ha hab h i x
      linarith only [h2,hx,(ih' x).trans (mul_le_of_le_one_left (en_nn hg x) hd')]
    have h3 : en G (f (e x) - f (f x)) ≤ d * en G x := by
      unfold f
      rw [← ideal_sub]
      exact (ideal_stable hg hz ha hab h _ _).trans (ih' x)
    have h4 := (ih' (e x)).trans (mul_le_mul_of_nonneg_left h1 h0)
    have h5 := en_le hg (e (e x)-f (e x)) (f (e x)-f (f x))
    rw [sub_add_sub_cancel] at h5
    have h6 : en G (e (e x)-f (f x)) ≤ 10*d*en G x := by linarith only [h3,h4,h5]
    rw [err_step hg',ideal,add_sub_add_left_eq_sub,←smul_sub,en_scale]
    have hw := weight_range ha hab i
    have hw' := pow_le_pow_left₀ hw.1 hw.2 2
    refine (mul_le_mul hw' h6 (en_nn hg _) (by positivity)).trans ?_
    rw [pow_succ (64:ℝ) i]
    unfold d
    linarith only [mul_nonneg (mul_nonneg (by positivity : 0 ≤ (64:ℝ)^i) hd) (en_nn hg x)]

theorem energy (hg : G.PosDef) (hz : Z.PosDef) (ha : 0 < a) (hab : a < b)
    (h : Interval G Z a b) (hg' : ∀ x, (g x).val = G *ᵥ x)
    (hd : 0 ≤ δ) (hq : Close G a b Z q δ)
    (i L : ℕ) (hL : 1 ≤ L) (hi : 64^i * δ ≤ 1)
    (hm : 200*(L:ℝ)*Real.sqrt (b/a) ≤ (2:ℝ)^i) (x : Vec n) :
    en G (err g q G a b i x) ≤ (2*(64^i*δ)+2*(1/2^(200*L))^2)*en G x := by
  have hp := propagation hg hz ha hab h hg' hd hq i hi x
  have hh := ideal_bound hg hz ha hab h i x (fun _ ht hu =>
    residual_bound ha hab.le ht hu hL (by exact_mod_cast hm))
  have h1 := en_le hg (err g q G a b i x - ideal G Z a b i x) (ideal G Z a b i x)
  rw [sub_add_cancel] at h1
  linarith only [hp,hh,h1]

theorem cost {cq cg : ℕ} (hq : ∀ x, (q x).ops ≤ cq) (hg : ∀ x, (g x).ops ≤ cg)
    (i : ℕ) (y : Vec n) :
    (solve g q a b i y).ops ≤ (2*2^i-1)*(cg+cq+3*n+3*i+12) := by
  induction i generalizing y with
  | zero =>
    simp only [solve,pow_zero]
    have := hq y
    omega
  | succ i ih =>
    let x := solve g q a b i y
    let z := g x.val
    let W := cg+cq+3*n+3*(i+1)+12
    have ho (v : Vec n) : (solve g q a b i v).ops ≤ (2*2^i-1)*W :=
      (ih v).trans (Nat.mul_le_mul_left _ (by unfold W; omega))
    have hh := ho y
    have ht := ho (y-z.val)
    have h1 := hg x.val
    have hm : 2*2^(i+1)-1 = (2*2^i-1)+(2*2^i-1)+1 := by
      rw [pow_succ]
      have : 0 < 2^i := by positivity
      omega
    rw [solve,hm,add_mul,add_mul,one_mul]
    change x.ops + z.ops + (solve g q a b i (y-z.val)).ops + 3*n + 3*i + 12 ≤ (2*2^i-1)*W+(2*2^i-1)*W+W
    change x.ops ≤ _ at hh
    change z.ops ≤ _ at h1
    have : cg+3*n+3*i+12 ≤ W := by unfold W; omega
    omega


def depth (a b : ℝ) (L : ℕ) := Nat.clog 2 (degree a b L)

theorem depth_bounds (ha : 0 < a) (hab : a ≤ b) {L : ℕ} (hl : 1 ≤ L) :
    200*(L:ℝ)*Real.sqrt (b/a) ≤ (2:ℝ)^depth a b L ∧
    (2:ℝ)^depth a b L ≤ 800*(L:ℝ)*Real.sqrt (b/a) := by
  have h := degree_bounds ha hab L
  have hi : degree a b L ≤ 2^depth a b L := Nat.le_pow_clog (by decide) _
  have hu : 2^depth a b L ≤ 2*degree a b L := by
    have he : 0 < degree a b L := by unfold degree; positivity
    by_cases ht : depth a b L = 0
    · rw [ht,pow_zero]; omega
    have hlt : 2^(depth a b L-1) < degree a b L := by
      exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt (by omega) (by decide))
    exact le_trans (by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ depth a b L)])
      (Nat.mul_le_mul_left 2 hlt.le)
  constructor
  · exact h.1.trans (by exact_mod_cast hi)
  · refine le_trans (b := 2*(degree a b L:ℝ)) (by exact_mod_cast hu) ?_
    linarith only [h.2]

#print axioms energy
#print axioms cost
end KE01.Doubling

