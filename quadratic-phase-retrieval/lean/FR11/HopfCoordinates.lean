module
public import FR11.HopfBudget

/-! # Rational operations on quaternion coordinates -/
@[expose] public section
noncomputable section
namespace FR11.Hopf.Generic
open Four

abbrev Vec (n : ℕ) := Fin n → V

def Known (K : Subfield ℝ) (z : V) := z.re ∈ K ∧ z.imI ∈ K ∧ z.imJ ∈ K ∧ z.imK ∈ K

variable {K : Subfield ℝ} {x y : V} {n : ℕ}

def All (K : Subfield ℝ) (X : Vec n) := ∀ j, Known K (X j)

theorem known_iff (K : Subfield ℝ) (z : V) : Known K z ↔ ∀ i, System.coord z i ∈ K := by
  constructor
  · rintro ⟨ha,hb,hc,hd⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩

theorem Known.zero (K : Subfield ℝ) : Known K 0 := by simp [Known]

theorem Known.one (K : Subfield ℝ) : Known K 1 := by simp [Known]

theorem Known.axis (K : Subfield ℝ) : Known K I := by simp [Known,I]

theorem Known.add (hx : Known K x) (hy : Known K y) : Known K (x+y) :=
  ⟨K.add_mem hx.1 hy.1,K.add_mem hx.2.1 hy.2.1,
   K.add_mem hx.2.2.1 hy.2.2.1,K.add_mem hx.2.2.2 hy.2.2.2⟩

theorem Known.sub (hx : Known K x) (hy : Known K y) : Known K (x-y) :=
  ⟨K.sub_mem hx.1 hy.1,K.sub_mem hx.2.1 hy.2.1,
   K.sub_mem hx.2.2.1 hy.2.2.1,K.sub_mem hx.2.2.2 hy.2.2.2⟩

theorem Known.scale (hx : Known K x) {r : ℝ} (hr : r ∈ K) : Known K (r • x) :=
  ⟨K.mul_mem hr hx.1, K.mul_mem hr hx.2.1,K.mul_mem hr hx.2.2.1,K.mul_mem hr hx.2.2.2⟩

theorem Known.conj (hx : Known K x) : Known K (star x) := by
  simp only [Known,Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  exact ⟨hx.1,K.neg_mem hx.2.1,K.neg_mem hx.2.2.1,K.neg_mem hx.2.2.2⟩

theorem Known.mul (hx : Known K x) (hy : Known K y) : Known K (x*y) := by
  rcases hx with ⟨a,b,c,d⟩
  rcases hy with ⟨e,f,g,h⟩
  simp only [Known, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  repeat' first | constructor | assumption | apply K.add_mem | apply K.mul_mem | apply K.neg_mem

theorem Known.normSq (hx : Known K x) : Quaternion.normSq x ∈ K := (hx.mul hx.conj).1

theorem Known.inv (hx : Known K x) : Known K x⁻¹ := by
  rw [Quaternion.inv_def]
  exact hx.conj.scale (K.inv_mem hx.normSq)

theorem Known.sum {ι : Type} {f : ι → V} {s : Finset ι} (h : ∀ i ∈ s, Known K (f i)) :
    Known K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Known.zero K
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem pay (x : V) : Cost 4 (fun K => Known K x) := by
  exact (((Cost.one x.re).merge ((Cost.one x.imI).merge
    ((Cost.one x.imJ).merge (Cost.one x.imK)))))

theorem pay_all (X : Vec n) : Cost (n*4) (fun K => All K X) :=
  Cost.allFin (P := fun i K => Known K (X i)) (fun _ => pay _)

theorem pay_omit (X : Vec n) (j : Fin n) :
    Cost ((n-1)*4) (fun K => ∀ i, i ≠ j → Known K (X i)) :=
  Cost.omit j (P := fun i K => Known K (X i)) (fun _ => pay _)

theorem pay_fixed {X : Vec n} {j : Fin n} (h : X j = 1) :
    Cost ((n-1)*4) (fun K => All K X) := by
  apply (pay_omit X j).map
  intro K hK i
  by_cases hi : i = j
  · rw [hi,h]; exact Known.one K
  · exact hK i hi

theorem pay_scalar_fixed {X : Vec n} {j : Fin n} {k : Fin 4} (h : System.coord (X j) k = 1) :
    Cost ((n-1)*4+3) (fun K => All K X) := by
  have hk : Cost 3 (fun K => Known K (X j)) := by
    have hp := Cost.omit k (P := fun i K => System.coord (X j) i ∈ K)
      (fun _ => Cost.one _)
    apply hp.map
    intro K hK
    rw [known_iff]
    intro i
    by_cases hi : i = k
    · rw [hi,h]; exact K.one_mem
    exact hK i hi
  apply ((pay_omit X j).merge hk).map
  rintro K ⟨hK,hj⟩ i
  by_cases hi : i = j
  · rwa [hi]
  exact hK i hi

def eval (a X : Vec n) := ∑ i, a i*X i

def right (X : Vec n) (z : V) : Vec n := fun i => X i * z

theorem eval_right (a X : Vec n) (z : V) : eval a (right X z) = eval a X * z := by
  simp only [eval,right,Finset.sum_mul,mul_assoc]

theorem eval_vec_add (a X Y : Vec n) : eval a (X + Y) = eval a X + eval a Y := by
  simp only [eval,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem eval_vec_smul (a X : Vec n) (t : ℝ) : eval a (t • X) = t • eval a X := by
  simp only [eval,Pi.smul_apply,mul_smul_comm,Finset.smul_sum]

def dot (x y : V) := (star x * y).re

def base (X Y : Vec n) := ∑ i, dot (X i) (Y i)

def scalar (a X Y : Vec n) := dot (eval a X) (eval a Y) + base X Y

theorem known_base {X Y : Vec n} (hx : All K X) (hy : All K Y) : base X Y ∈ K :=
  K.sum_mem (fun i _ => ((hx i).conj.mul (hy i)).1)

theorem dot_right (x y z : V) :
    dot (x*z) (y*z) = Quaternion.normSq z * dot x y := by
  simp [dot, Quaternion.normSq_def']
  ring

theorem scalar_right (a X Y : Vec n) (z : V) :
    scalar a (right X z) (right Y z) = Quaternion.normSq z * scalar a X Y := by
  simp only [scalar,eval_right,base,right,dot_right,mul_add,Finset.mul_sum]

theorem cross_right (x y z : V) : cross I (x*z) (y*z) = star z * cross I x y * z := by
  simp [cross,star_mul,mul_assoc,mul_add,add_mul]

theorem dot_comm (x y : V) : dot x y = dot y x := by
  simp [dot]
  ring

theorem dot_add (x y z : V) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul]

theorem dot_scale (x y : V) (r : ℝ) : dot (r • x) y = r * dot x y := by
  simp [dot]

theorem scalar_comm (a X Y : Vec n) : scalar a X Y = scalar a Y X := by
  simp only [scalar,base,dot_comm (eval a X),dot_comm (X _)]

theorem scalar_add (a X Y Z : Vec n) : scalar a (X+Y) Z = scalar a X Z + scalar a Y Z := by
  simp only [scalar,base,eval_vec_add,Pi.add_apply,dot_add,Finset.sum_add_distrib]
  ring

theorem scalar_scale (a X Y : Vec n) (r : ℝ) : scalar a (r • X) Y = r * scalar a X Y := by
  simp only [scalar,base,eval_vec_smul,Pi.smul_apply,dot_scale,mul_add,Finset.mul_sum]

end FR11.Hopf.Generic
