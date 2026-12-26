module
public import SP03.SymFourthLayout

/-! Base eight is enough to encode exponents of any monomial of total
degree at most seven. This identifies a product solely from the sum
of the signatures of its two factors. -/
@[expose] public section
noncomputable section
namespace SP03.SymFourth
open MvPolynomial SymHidden SymBoundary SymFlag
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def encode {n : ℕ} (x : Fin n → ℕ) := ∑ i, x i * 8^i.val

theorem decode {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, e i < 8) (i : Fin n) :
    encode e / 8^i.val % 8 = e i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have a : encode e = e 0 + 8 * encode (fun i : Fin n => e i.succ) := by
      rw [encode,Fin.sum_univ_succ,encode,Finset.mul_sum]
      simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      ring
    rw [a]
    induction i using Fin.cases with
    | zero => simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (he 0)]
    | succ i =>
      rw [Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (he 0),zero_add]
      exact ih _ (fun j => he j.succ) i

def poly (e : Letter → ℕ) : R := ∏ i, (X i)^e i
def value (z : ℕ) : R := poly (fun i => z / 8^i.val % 8)

def Form (d z : ℕ) (q : R) : Prop :=
  ∃ e : Letter → ℕ, (∀ i, e i ≤ d) ∧ encode e = z ∧ poly e = q

namespace Form
variable {d z : ℕ} {q : R}

theorem one : Form 0 0 1 :=
  ⟨fun _ => 0,fun _ => le_rfl,by simp [encode],by simp [poly]⟩

theorem mul {c w : ℕ} {p : R} (h : Form d z q) (k : Form c w p) :
    Form (d+c) (z+w) (q*p) := by
  obtain ⟨e,he,rfl,rfl⟩ := h
  obtain ⟨f,hf,rfl,rfl⟩ := k
  refine ⟨fun i => e i + f i,fun i => Nat.add_le_add (he i) (hf i),?_,?_⟩
  · simp only [encode,add_mul,Finset.sum_add_distrib]
  simp only [poly,pow_add,Finset.prod_mul_distrib]

theorem pure (i : Letter) (n : ℕ) : Form n (n * single i.val) ((X i)^n) := by
  let e : Letter → ℕ := fun j => if j = i then n else 0
  have a : single i.val = 8^i.val := by
    rw [single,Nat.shiftLeft_eq,one_mul,pow_mul,show (2:ℕ)^3=8 by decide]
  refine ⟨e,fun j => by dsimp [e]; split <;> omega,?_,?_⟩
  · simp [encode,e,ite_mul,a]
  rw [poly,Finset.prod_eq_single i]
  · simp [e]
  · intro j _ ne; simp [e,ne]
  simp

theorem var (i : Letter) : Form 1 (single i.val) (X i) := by
  simpa only [one_mul,pow_one] using pure i 1

theorem eq (h : Form d z q) (hd : d ≤ 7) : value z = q := by
  obtain ⟨e,he,rfl,rfl⟩ := h
  apply congrArg poly
  ext i
  exact decode e (fun j => Nat.lt_succ_of_le ((he j).trans hd)) i
end Form

def wordPoly : ℕ → ℕ → R
  | 0,_ => 1
  | d+1,x => X (⟨x%32,Nat.mod_lt _ (by decide)⟩ : Letter) * wordPoly d (x/32)

theorem word_form (d x : ℕ) : Form d (sigWord d x) (wordPoly d x) := by
  induction d generalizing x with
  | zero => exact Form.one
  | succ d ih =>
    rw [sigWord,wordPoly,show d+1 = 1+d by omega]
    exact (Form.var ⟨x%32,Nat.mod_lt _ (by decide)⟩).mul (ih (x/32))

theorem pair_form (b : Basis) (g k : ℕ) :
    let c := SymBoundary.pair Tables.cols (b.col g k)
    Form 2 (single c.1.val + single c.2.val) (b.term g k) :=
  (Form.var _).mul (Form.var _)

theorem cut_mul {p : Bool} {d m : ℕ} {q : R} (h : q ∈ cut p d m) (i : Letter) :
    X i * q ∈ cut p (d+1) m := by
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp h
  rw [← eq,mul_add]
  exact Submodule.mem_sup.mpr ⟨_,Macaulay.Steps.times hu i,_,Ideal.mul_mem_left (axes m) _ hv,rfl⟩

theorem word_mul {p : Bool} {m : ℕ} {q : R} (h : q ∈ cut p 2 m) (d x : ℕ) :
    wordPoly d x * q ∈ cut p (d+2) m := by
  induction d generalizing x with
  | zero => simpa only [wordPoly,one_mul] using h
  | succ d ih =>
    rw [wordPoly,mul_assoc,show d+1+2=d+2+1 by omega]
    exact cut_mul (ih _) _

#print axioms Form.eq
#print axioms word_mul
end SP03.SymFourth
end
