import Mathlib

open scoped BigOperators

namespace Kinser

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private noncomputable def dim (U : Submodule K V) : ℤ := Module.finrank K U

private lemma dim_mod (A B : Submodule K V) :
    dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B := by
  unfold dim
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B

private lemma dim_mono {A B : Submodule K V} (h : A ≤ B) : dim A ≤ dim B := by
  unfold dim
  exact_mod_cast Submodule.finrank_mono h

omit [FiniteDimensional K V] in
private lemma two_sup (A B C : Submodule K V) :
    (A ⊔ C) ⊔ (B ⊔ C) = A ⊔ B ⊔ C := by
  simp only [sup_assoc, sup_left_comm C B, sup_idem]

private lemma added_dimension (U A B C : Submodule K V) (ha : U ≤ A) (hb : U ≤ B) :
    dim U - dim (U ⊓ C) ≤ dim (A ⊔ C) + dim (B ⊔ C) - dim (A ⊔ B ⊔ C) - dim C := by
  have hd := dim_mod U C
  have ht := dim_mod (A ⊔ C) (B ⊔ C)
  rw [two_sup] at ht
  have hle := dim_mono (le_inf (sup_le_sup_right ha C) (sup_le_sup_right hb C))
  linarith

private def common (S : ℕ → Submodule K V) : ℕ → Submodule K V
  | 0 => S 0
  | n + 1 => common S n ⊓ S (n + 1)

omit [FiniteDimensional K V] in
private lemma common_first (S : ℕ → Submodule K V) (n : ℕ) : common S n ≤ S 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact inf_le_left.trans ih

omit [FiniteDimensional K V] in
private lemma common_last (S : ℕ → Submodule K V) (n : ℕ) : common S n ≤ S n := by
  cases n with
  | zero => exact le_rfl
  | succ => exact inf_le_right

private lemma telescope (B : Submodule K V) (S : ℕ → Submodule K V) (n : ℕ) :
    dim B - dim (B ⊓ common S n) ≤ dim (B ⊔ S 0) - dim (S 0) +
      ∑ i ∈ Finset.range n,
        (dim (B ⊔ S (i + 1)) + dim (S i ⊔ S (i + 1)) -
          dim (B ⊔ S i ⊔ S (i + 1)) - dim (S (i + 1))) := by
  induction n with
  | zero =>
      simp [common]
      linarith [dim_mod B (S 0)]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := added_dimension (B ⊓ common S n) B (S n) (S (n + 1))
        inf_le_left (inf_le_right.trans (common_last S n))
      rw [inf_assoc, ← common] at h
      linarith

/-- Kinser's rank inequality. `A`, `B`, `S 0`, …, `S n` are the subspaces in order. -/
theorem rank_inequality (A B : Submodule K V) (S : ℕ → Submodule K V) (n : ℕ) :
    dim (A ⊔ B) + dim (A ⊔ S 0 ⊔ S n) + dim (S 0) +
      (∑ i ∈ Finset.range n, (dim (S (i + 1)) + dim (B ⊔ S i ⊔ S (i + 1)))) ≤
    dim (A ⊔ S 0) + dim (A ⊔ S n) + dim (B ⊔ S 0) +
      (∑ i ∈ Finset.range n, (dim (B ⊔ S (i + 1)) + dim (S i ⊔ S (i + 1)))) := by
  let W := common S n
  have hsum := telescope B S n
  simp only [sub_sub, Finset.sum_sub_distrib, add_comm] at hsum
  have hCover : dim (A ⊔ B) ≤ dim ((A ⊔ W) ⊔ B) :=
    dim_mono (sup_le_sup_right le_sup_left B)
  have hInf : dim (B ⊓ W) ≤ dim ((A ⊔ W) ⊓ B) :=
    dim_mono (le_inf (inf_le_right.trans le_sup_right) inf_le_left)
  have hBase := dim_mod (A ⊔ W) B
  have hTop := dim_mod (A ⊔ S 0) (A ⊔ S n)
  have hSup : (A ⊔ S 0) ⊔ (A ⊔ S n) = A ⊔ S 0 ⊔ S n := by
    simp only [sup_assoc, sup_left_comm (S 0) A, sup_left_idem]
  rw [hSup] at hTop
  have hW : dim (A ⊔ W) ≤ dim ((A ⊔ S 0) ⊓ (A ⊔ S n)) :=
    dim_mono (le_inf (sup_le_sup_left (common_first S n) A)
      (sup_le_sup_left (common_last S n) A))
  dsimp [W] at hCover hInf hBase hW
  linarith

#print axioms rank_inequality

end Kinser
