module

public import FR11.GeneralRealGain

/-!
# The sharp real lower bound at squared gain 1 - 2/d
-/

@[expose] public section
noncomputable section

open Matrix

namespace FR11.RealStability

variable {d n m : ℕ}

abbrev embed (d : ℕ) : Mat d →+* Pauli.Mat d := Complex.ofRealHom.mapMatrix

theorem embed_real (M : Mat d) : Stability.Period.bar (embed d M) = embed d M := by
  ext
  simp [Stability.Period.bar,embed]

theorem embed_trace (M : Mat d) : trace (embed d M) = (↑(trace M) : ℂ) := by
  simp [embed,trace]

theorem embed_hermitian {M : Mat d} (h : M.IsHermitian) : (embed d M).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  have he : M j i = M i j := by simpa using h.apply i j
  simp [embed,he]

def augmented (A : Family ℝ d m) : Space d →ₗ[ℝ] (ℝ × (Fin m → ℝ)) where
  toFun x := (trace (decode d x),linearMeasurement A (decode d x))
  map_add' x y := by simp
  map_smul' c x := by simp

abbrev Traceless (A : Family ℝ d m) := LinearMap.ker (augmented A)

def represent (A : Family ℝ d m) : Traceless A →ₗ[ℝ] Mat d :=
  (decode d).comp (Traceless A).subtype

theorem augmented_nullity (A : Family ℝ d m) :
    ambient d ≤ 1 + m + Module.finrank ℝ (Traceless A) := by
  have hr := (augmented A).range.finrank_le
  rw [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at hr
  have hn := (augmented A).finrank_range_add_finrank_ker
  rw [dimension] at hn
  exact hn.ge.trans (Nat.add_le_add_right hr _)

variable {A : Family ℝ d m}

theorem represent_ne {x : Traceless A} (hx : x ≠ 0) : represent A x ≠ 0 := by
  intro he
  exact hx (Subtype.ext (decode_injective (he.trans (map_zero (decode d)).symm)))

theorem traceless (x : Traceless A) : trace (represent A x) = 0 :=
  congrArg Prod.fst (LinearMap.mem_ker.mp x.property)

def Rigid (A : Family ℝ d m) : Prop :=
  ∀ X : Mat d, X.IsHermitian → X.trace = 0 → linearMeasurement A X = 0 →
    X ≠ 0 → ∃ a : ℝ, 0 < a ∧ X * X = a • (1 : Mat d)

theorem Rigid.square_ne (h : Rigid A) {x : Traceless A} (hx : x ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ represent A x * represent A x = a • (1 : Mat d) :=
  h _ (decode_hermitian _) (traceless x)
    (congrArg Prod.snd (LinearMap.mem_ker.mp x.property)) (represent_ne hx)

theorem Rigid.square (h : Rigid A) (x : Traceless A) :
    ∃ a : ℝ, represent A x * represent A x = a • (1 : Mat d) := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  obtain ⟨a,_,ha⟩ := h.square_ne hx
  exact ⟨a,ha⟩

theorem Rigid.unit_scale (h : Rigid A) {x : Traceless A} (hx : x ≠ 0) :
    ∃ c : ℝ, represent A (c • x) * represent A (c • x) = 1 := by
  obtain ⟨a,ha,he⟩ := h.square_ne hx
  refine ⟨(Real.sqrt a)⁻¹,?_⟩
  rw [map_smul,Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul,
    ← mul_inv,Real.mul_self_sqrt ha.le,inv_mul_cancel₀ ha.ne',one_smul]

theorem Rigid.anti_of_trace (h : Rigid A) (hd : 0 < d)
    {x y : Traceless A} (ht : trace (represent A x * represent A y) = 0) :
    represent A x * represent A y = -(represent A y * represent A x) := by
  obtain ⟨a,ha⟩ := h.square x
  obtain ⟨b,hb⟩ := h.square y
  obtain ⟨c,hc⟩ := h.square (x + y)
  let X := represent A x
  let Y := represent A y
  have hz : X * Y + Y * X = (c - a - b) • (1 : Mat d) := by
    rw [map_add,add_mul,mul_add,mul_add] at hc
    rw [sub_smul,sub_smul,← hc,← ha,← hb]
    unfold X Y
    abel
  have hh := congrArg Matrix.trace hz
  rw [trace_add,trace_mul_comm Y X,ht,zero_add,trace_smul,trace_one,Fintype.card_fin,
    smul_eq_mul] at hh
  have h0 := (mul_eq_zero.mp hh.symm).resolve_right
    (show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne')
  rw [h0,zero_smul] at hz
  exact eq_neg_of_add_eq_zero_left hz

structure Involutions (G : Family ℝ d n) : Prop where
  squares : ∀ i, G i * G i = 1
  anti : ∀ i j, i ≠ j → G i * G j = -(G j * G i)

theorem Involutions.complexify {G : Family ℝ d n} (h : Involutions G) :
    Stability.Involutions (embed d ∘ G) := by
  constructor
  · intro i
    simp only [Function.comp_apply,← map_mul,h.squares,map_one]
  · intro i j hne
    simp only [Function.comp_apply,← map_mul,h.anti i j hne,map_neg]

def contractions (xs : Fin n → Traceless A) : Traceless A →ₗ[ℝ] (Fin n → ℝ) where
  toFun y i := trace (represent A y * represent A (xs i))
  map_add' y z := by funext i; simp [add_mul]
  map_smul' c y := by funext i; simp

theorem extend_family (xs : Fin n → Traceless A)
    (h : n < Module.finrank ℝ (Traceless A)) :
    ∃ y : Traceless A, y ≠ 0 ∧ contractions xs y = 0 := by
  by_contra! he
  have hi : Function.Injective (contractions xs) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun y hy => by_contra fun hn => he y hn hy
  have hr := LinearMap.finrank_le_finrank_of_injective (f := contractions xs) hi
  rw [Module.finrank_pi, Fintype.card_fin] at hr
  exact h.not_ge hr

theorem Rigid.generators (h : Rigid A) (hd : 0 < d)
    (n : ℕ) (hn : n ≤ Module.finrank ℝ (Traceless A)) :
    ∃ xs : Fin n → Traceless A, Involutions (represent A ∘ xs) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨xs,hx⟩ := ih (by omega)
    obtain ⟨y,hy,ht⟩ := extend_family xs hn
    obtain ⟨c,hc⟩ := h.unit_scale hy
    let ys : Fin (n+1) → Traceless A := Fin.cons (α := fun _ => Traceless A) (c • y) xs
    have hanti (i : Fin n) :
        represent A (c • y) * represent A (xs i) =
          -(represent A (xs i) * represent A (c • y)) := by
      apply h.anti_of_trace hd
      exact congrFun ((contractions xs).map_smul c y |>.trans (by rw [ht, smul_zero])) i
    refine ⟨ys, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hc
      | succ i => exact hx.squares i
    · intro i j hne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hne rfl).elim
        | succ j => exact hanti j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (neg_eq_iff_eq_neg.mp (hanti i).symm)
        | succ j => exact hx.anti i j (fun he => hne (congrArg Fin.succ he))

def generatorCount (d : ℕ) : ℕ :=
  if 2 ∣ d then Stability.Period.size (d.factorization 2) else 0

def stableCount (d : ℕ) : ℕ := ambient d - (generatorCount d + 1)

theorem Rigid.count (h : Rigid A) (hd : 0 < d) : stableCount d ≤ m := by
  have hn := augmented_nullity A
  obtain ⟨xs,hg⟩ := h.generators hd (Module.finrank ℝ (Traceless A)) le_rfl
  have hb := Stability.Period.bound hg.complexify (fun _ => embed_real _) hd
  unfold stableCount generatorCount
  split
  · omega
  · rename_i ho
    have hz : ¬ 0 < Module.finrank ℝ (Traceless A) := by
      intro hp
      let i : Fin (Module.finrank ℝ (Traceless A)) := ⟨0,hp⟩
      apply ho
      apply Stability.even_of_generator (hg.complexify.squares i)
      rw [Function.comp_apply,embed_trace,Function.comp_apply,traceless,Complex.ofReal_zero]
    omega

theorem Saturated.count (h : Saturated A) (hd : 0 < d) : stableCount d ≤ m :=
  Rigid.count (A := A) (fun _ => scalar_square h) hd

end FR11.RealStability
