import Mathlib

namespace CoxeterDeletion

/-- Pair the restricted label equation with a solution of the transpose equation. -/
theorem block_sum {V : Type*} [Fintype V]
    (A : V → V → ℚ) (x ρ b : V → ℚ) (k : ℚ)
    (hx : ∀ i, (∑ j, A i j * x j) = k * b i)
    (hρ : ∀ j, (∑ i, ρ i * A i j) = 1) :
    (∑ j, x j) = k * ∑ i, ρ i * b i := by
  calc
    (∑ j, x j) = ∑ j, (∑ i, ρ i * A i j) * x j := by simp only [hρ, one_mul]
    _ = ∑ i, ρ i * ∑ j, A i j * x j := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = k * ∑ i, ρ i * b i := by
      simp only [hx, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- After block elimination it suffices to check the attachment weights. -/
theorem deletion_reduction {I : Type*} [Fintype I] {V : I → Type*}
    [∀ i, Fintype (V i)] (A : ∀ i, V i → V i → ℚ)
    (x ρ b : ∀ i, V i → ℚ) (k : ℚ) (h : I → ℚ)
    (hx : ∀ i v, (∑ w, A i v w * x i w) = k * b i v)
    (hρ : ∀ i w, (∑ v, ρ i v * A i v w) = 1)
    (ha : (∑ i, (∑ v, ρ i v * b i v) / h i) = 1) :
    (∑ i, (∑ v, x i v) / h i) = k := by
  calc
    (∑ i, (∑ v, x i v) / h i) =
        ∑ i, k * ((∑ v, ρ i v * b i v) / h i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [block_sum (A i) (x i) (ρ i) (b i) k (hx i) (hρ i), mul_div_assoc]
    _ = k := by rw [← Finset.mul_sum, ha, mul_one]

/-- The transpose solution for an (A_m) path, with zero boundary values. -/
def pathWeight (m j : ℕ) : ℚ := (j : ℚ) * ((m : ℚ) + 1 - j) / 2

theorem pathWeight_boundary (m : ℕ) :
    pathWeight m 0 = 0 ∧ pathWeight m (m + 1) = 0 := by
  simp [pathWeight, Nat.cast_add]

theorem pathWeight_second_difference (m j : ℕ) (hj : 1 ≤ j) :
    2 * pathWeight m j - pathWeight m (j - 1) - pathWeight m (j + 1) = 1 := by
  simp only [pathWeight, Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
  ring

/-- The endpoint attachments of the (A_1,A_2,A_5) components in the (E_8) example. -/
theorem e8_central_attachment :
    pathWeight 1 1 / 2 + pathWeight 2 1 / 3 + pathWeight 5 1 / 6 = 1 := by
  norm_num [pathWeight]

/-- The ordinary long-root example in affine G₂. -/
theorem g2_long : (1 : ℚ) / 2 + 3 / 2 = 2 := by norm_num

/-- The dual short-root example in affine G₂. -/
theorem g2_short : ((1 : ℚ) + 2) / 3 = 1 := by norm_num

#print axioms deletion_reduction
#print axioms pathWeight_second_difference
#print axioms e8_central_attachment
#print axioms g2_long
#print axioms g2_short

end CoxeterDeletion
