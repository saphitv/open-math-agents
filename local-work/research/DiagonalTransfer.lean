import Mathlib

namespace DiagonalTransfer

open Matrix

/-- Each zero diagonal entry contributes one kernel dimension. -/
theorem nullity_diagonal {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [DecidableEq K] (a : ι → K) :
    Module.finrank K (diagonal a).mulVecLin.ker = Fintype.card {i // a i = 0} := by
  have h := (diagonal a).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  change (diagonal a).rank + Module.finrank K (diagonal a).mulVecLin.ker = Fintype.card ι at h
  rw [rank_diagonal] at h
  have hc := Fintype.card_subtype_compl (fun i => a i = 0)
  rw [hc] at h
  have hle : Fintype.card {i // a i = 0} ≤ Fintype.card ι :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  omega

variable {ι R α : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- Doubling the state space records one marked transition in the upper-right block. -/
def marked (T : α → Matrix ι ι R) (w : α → ℕ) (a : α) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks (T a) (w a • T a) 0 (T a)

theorem marked_word (T : α → Matrix ι ι R) (w : α → ℕ) (xs : List α) :
    (xs.map (marked T w)).prod =
      fromBlocks (xs.map T).prod ((xs.map w).sum • (xs.map T).prod) 0 (xs.map T).prod := by
  induction xs with
  | nil => simp [fromBlocks_one]
  | cons a xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, marked, fromBlocks_multiply,
      mul_zero, zero_mul, smul_zero, add_zero, mul_smul_comm, smul_mul_assoc, add_nsmul,
      add_comm]

/-- Sum over all letters before taking powers to accumulate the marked path counts. -/
def transferWeight (T Z : Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 0
  | n + 1 => T ^ n * Z + transferWeight T Z n * T

theorem marked_power (T Z : Matrix ι ι R) (n : ℕ) :
    (fromBlocks T Z 0 T) ^ n = fromBlocks (T ^ n) (transferWeight T Z n) 0 (T ^ n) := by
  induction n with
  | zero => simp [transferWeight, fromBlocks_one]
  | succ n ih => simp [pow_succ, ih, transferWeight, fromBlocks_multiply]

/-- Cayley–Hamilton gives a monic recurrence for the transfer-matrix powers. -/
theorem power_recurrence {J S : Type*} [Fintype J] [DecidableEq J] [CommRing S]
    (M : Matrix J J S) (n : ℕ) :
    (∑ i ∈ Finset.range (M.charpoly.natDegree + 1),
      M.charpoly.coeff i • M ^ (n + i)) = 0 := by
  calc
    _ = M ^ n * ∑ i ∈ Finset.range (M.charpoly.natDegree + 1),
        M.charpoly.coeff i • M ^ i := by
      simp_rw [Finset.mul_sum, mul_smul_comm, ← pow_add]
    _ = 0 := by rw [← Polynomial.aeval_eq_sum_range, Matrix.aeval_self_charpoly, mul_zero]

/-- In particular, every marked count satisfies the same finite recurrence. -/
theorem marked_recurrence {J S : Type*} [Fintype J] [DecidableEq J] [CommRing S]
    (T Z : Matrix J J S) (n : ℕ) (i j : J) :
    let M := fromBlocks T Z 0 T
    (∑ k ∈ Finset.range (M.charpoly.natDegree + 1),
      M.charpoly.coeff k * transferWeight T Z (n + k) i j) = 0 := by
  dsimp only
  have h := congrArg (fun A : Matrix (J ⊕ J) (J ⊕ J) S => A (Sum.inl i) (Sum.inr j))
    (power_recurrence (fromBlocks T Z 0 T) n)
  simpa only [Matrix.sum_apply, Matrix.smul_apply, marked_power, fromBlocks_apply₁₂,
    smul_eq_mul, Matrix.zero_apply] using h

#print axioms marked_recurrence
#print axioms power_recurrence
#print axioms nullity_diagonal
#print axioms marked_word
#print axioms marked_power

end DiagonalTransfer
