module
public import SP03.TrioMass

/-! Aligning a nonisotropic reference row leaves two ordered frames for each repeated-spectrum center. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}

variable {X Y : ComplexMat 3} {P Q E H : Frame 3 ℂ} {K L : Sq 2 ℂ}
variable {l : Fin 2 → ℂ}


variable {V W : Fin 3 → Slice.Four.V ℂ}

theorem Record.turn (f : Record d X P Q (fun _ => u)) (k : Kᵀ*K=1) :
    Record d X (P*K) (Q*K) (fun _ => u) := by
  obtain ⟨D,b⟩ := f.dual
  have l : diagonal (fun _ : Fin 2 => u)=u • (1 : Sq 2 ℂ) := by
    ext i j; by_cases e : i=j <;> simp [e]
  refine ⟨?_,?_,?_,?_,?_,⟨D*K,?_⟩,f.crit,f.hits⟩
  · rw [f.prod,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc P,mul_eq_one_comm.mp k,
      Matrix.mul_one]
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᵀ,f.norm,Matrix.one_mul,k]
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Qᵀ,f.gram,l,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,k]
  · simp only [transpose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (Pᵀ*std 3 ℂ) P,f.isot,Matrix.zero_mul,Matrix.mul_zero]
  · simp only [transpose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (Qᵀ*std 3 ℂ) Q,f.isoQ,Matrix.zero_mul,Matrix.mul_zero]
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᵀ,b,Matrix.one_mul,k]

def align (a b : ℂ) : Sq 2 ℂ :=
  (rt (a^2+b^2))⁻¹ • !![a,-b;b,a]

theorem align_orth (m : a^2+b^2≠0) : (align a b)ᵀ*align a b=1 := by
  let v := rt (a^2+b^2)
  have z : v^2=a^2+b^2 := rt_sq _
  have i : v≠0 := fun h => m (by rw [← z,h];ring)
  have s : v⁻¹^2*(a^2+b^2)=1 := by rw [← z,← mul_pow,inv_mul_cancel₀ i,one_pow]
  ext k l
  unfold align
  change (((v⁻¹ • !![a,-b;b,a])ᵀ * (v⁻¹ • !![a,-b;b,a])) k l) = _
  fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination s

def Aligned (P : Frame 3 ℂ) :=
  P (.inl 0) 0=rt (mass P 0) ∧ P (.inl 0) 1=0

theorem aligned (n : mass P 0≠0) :
    Aligned (P*align (P (.inl 0) 0) (P (.inl 0) 1)) := by
  let a := P (.inl 0) 0
  let b := P (.inl 0) 1
  let M := P*align a b
  have z : (rt (a^2+b^2))^2=a^2+b^2 := rt_sq _
  have k : rt (a^2+b^2)≠0 := fun e => n (by change a^2+b^2=0;rw [← z,e];ring)
  have x : M (.inl 0) 0=rt (a^2+b^2) := by
    simp [M,align,Matrix.mul_apply,Fin.sum_univ_two,a,b] at k z ⊢
    field_simp
    linear_combination -z
  have y : M (.inl 0) 1=0 := by
    simp [M,align,Matrix.mul_apply,Fin.sum_univ_two,a,b];ring
  change Aligned M
  refine ⟨?_,y⟩
  rw [mass,x,y,z,zero_pow (by decide : 2≠0),add_zero]

end Trio

end SP03.Series.Gauge.Plane
end

