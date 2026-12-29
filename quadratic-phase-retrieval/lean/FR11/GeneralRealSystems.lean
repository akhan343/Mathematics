module

public import FR11.GeneralRealWords

/-!
# Periodic construction of maximal symmetric anticommuting systems
-/

@[expose] public section
noncomputable section

open Matrix
namespace FR11.RealStability

open Stability.Period (size)
variable {a b d m n : ℕ}

theorem Realizable.mix (h : Realizable a (m+1)) (h' : Realizable b n) :
    Realizable (a*b) (m+n) := by
  obtain ⟨G,hg,hh⟩ := h
  obtain ⟨H,hj,hi⟩ := h'
  let T := Fin.append (fun i : Fin m => tensor (G i.succ) (1 : Mat b))
    (fun j : Fin n => tensor (G 0) (H j))
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => unfold T; rw [Fin.append_left,tensor_mul,hg.squares,one_mul,tensor_one]
    | right j => unfold T; rw [Fin.append_right,tensor_mul,hg.squares,hj.squares,tensor_one]
  · intro i j hne
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        have he : i ≠ j := fun h => hne (congrArg (Fin.castAdd n) h)
        unfold T; rw [Fin.append_left,Fin.append_left,tensor_mul,tensor_mul,
          hg.anti i.succ j.succ (by simpa using he),tensor_neg_left]
      | right j =>
        unfold T; rw [Fin.append_left,Fin.append_right,tensor_mul,tensor_mul,
          hg.anti _ 0 (Fin.succ_ne_zero _),one_mul,mul_one,tensor_neg_left]
    | right i =>
      cases j using Fin.addCases with
      | left j =>
        unfold T; rw [Fin.append_right,Fin.append_left,tensor_mul,tensor_mul,
          hg.anti 0 _ (Ne.symm (Fin.succ_ne_zero _)),one_mul,mul_one,tensor_neg_left]
      | right j =>
        have he : i ≠ j := fun h => hne (congrArg (Fin.natAdd m) h)
        unfold T; rw [Fin.append_right,Fin.append_right,tensor_mul,tensor_mul,
          hj.anti _ _ he,tensor_neg_right]
  · intro i
    cases i using Fin.addCases with
    | left i =>
      unfold T; rw [Fin.append_left,IsHermitian,tensor_star,(hh _).eq,conjTranspose_one]
    | right i =>
      unfold T; rw [Fin.append_right,IsHermitian,tensor_star,(hh _).eq,(hi _).eq]

theorem Realizable.repeat (h : Realizable a n) (b : ℕ) : Realizable (a*b) n := by
  obtain ⟨G,hg,hh⟩ := h
  refine ⟨fun i => tensor (G i) (1 : Mat b),⟨fun i => ?_,fun i j hij => ?_⟩,fun i => ?_⟩
  · rw [tensor_mul,hg.squares,one_mul,tensor_one]
  · rw [tensor_mul,tensor_mul,hg.anti i j hij,tensor_neg_left]
  · rw [IsHermitian,tensor_star,(hh _).eq,conjTranspose_one]

theorem size_period (k : ℕ) : size (k+4) = 8 + size k := by
  unfold size
  split_ifs <;> omega

theorem realize_pow : ∀ k : ℕ, Realizable (2^k) (size k)
  | 0 => Word.base0
  | 1 => Word.base1
  | 2 => Word.base2
  | 3 => Word.base3
  | k+4 => by
    rw [size_period, show (2:ℕ)^(k+4) = 16*2^k by ring]
    exact Word.base4.mix (realize_pow k)

structure Spin (G : Family ℝ d n) : Prop extends Involutions G where
  herm : ∀ i, (G i).IsHermitian
  traceless : ∀ i, trace (G i) = 0

theorem Spin.from_system (h : Realizable d n) (hn : 2 ≤ n) :
    ∃ G : Family ℝ d n, Spin G := by
  obtain ⟨G,hg,hh⟩ := h
  refine ⟨G,hg,hh,fun i => ?_⟩
  obtain ⟨j,hj⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff,hi]⟩
    · exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff,Ne.symm hi]⟩
  have he := Stability.anti_trace (hg.complexify.squares j) (hg.complexify.anti j i hj)
  rwa [Function.comp_apply,embed_trace,Complex.ofReal_eq_zero] at he

theorem Spin.exists_max (hd : 0 < d) : ∃ G : Family ℝ d (generatorCount d), Spin G := by
  unfold generatorCount
  by_cases he : 2 ∣ d
  · rw [ite_eq_left he]
    have hk : 1 ≤ d.factorization 2 := by
      apply (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mp
      simpa using he
    apply Spin.from_system
    · obtain ⟨b,hb⟩ : 2^(d.factorization 2) ∣ d := Nat.ordProj_dvd d 2
      exact (show Realizable d (size (d.factorization 2)) from
        Eq.mp (congrArg (fun a => Realizable a (size (d.factorization 2))) hb.symm)
          ((realize_pow _).repeat b))
    · unfold size
      split_ifs <;> omega
  · rw [ite_eq_right he]
    exact ⟨Fin.elim0,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem Spin.complexify {G : Family ℝ d n} (h : Spin G) : Stability.Spin (embed d ∘ G) := by
  exact ⟨h.toInvolutions.complexify,fun i => embed_hermitian (h.herm i),
    fun i => by rw [Function.comp_apply,embed_trace,h.traceless,Complex.ofReal_zero]⟩

end FR11.RealStability
