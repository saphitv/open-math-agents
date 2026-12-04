import Mathlib

namespace PaleyCompression

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For the centered matrix, the Gram identity bounds every quadratic form. -/
theorem gram_bound (A : Matrix ι ι ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hA : Aᵀ * A = q • (1 : Matrix ι ι ℝ) - Matrix.of (fun (_ _ : ι) => (1 : ℝ))) (x : ι → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ Real.sqrt q * ∑ i, (x i)^2 := by
  let J : Matrix ι ι ℝ := fun _ _ => 1
  have hJ : x ⬝ᵥ (J *ᵥ x) = (∑ i, x i)^2 := by
    simp only [J, mulVec, dotProduct, one_mul, ← Finset.sum_mul, pow_two]
  have hsq : ∑ i, ((A *ᵥ x) i)^2 ≤ q * ∑ i, (x i)^2 := by
    calc
      _ = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        simp only [dotProduct, pow_two]
      _ = q * (∑ i, (x i)^2) - (∑ i, x i)^2 := by
        change Aᵀ * A = q • (1 : Matrix ι ι ℝ) - J at hA
        rw [hA, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, hJ]
        simp only [smul_eq_mul, dotProduct, pow_two]
      _ ≤ _ := sub_le_self _ (sq_nonneg _)
  have hx : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hx)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hq]
  calc
    _ ≤ (∑ i, (x i)^2) * ∑ i, ((A *ᵥ x) i)^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      calc
        _ ≤ (∑ i, (x i)^2) * (q * ∑ i, (x i)^2) := mul_le_mul_of_nonneg_left hsq hx
        _ = _ := by ring

/-- The bound passes to an arbitrary principal submatrix by zero extension. -/
theorem supported_bound (A : Matrix ι ι ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hA : Aᵀ * A = q • (1 : Matrix ι ι ℝ) - Matrix.of (fun (_ _ : ι) => (1 : ℝ)))
    (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∉ s, x i = 0) :
    |∑ j ∈ s, ∑ i ∈ s, x i * A i j * x j| ≤ Real.sqrt q * ∑ i ∈ s, (x i)^2 := by
  have hs : ∑ i ∈ s, (x i)^2 = ∑ i, (x i)^2 :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [hx i hi])
  have hqform : (∑ j ∈ s, ∑ i ∈ s, x i * A i j * x j) = x ⬝ᵥ (A *ᵥ x) := by
    rw [dot_mulVec_eq_sum_sum]
    calc
      _ = ∑ j ∈ s, ∑ i, x i * A i j * x j := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [hx i hi])
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [hx j hj])
  rw [hs, hqform]
  exact gram_bound A q hq hA x

#print axioms gram_bound
#print axioms supported_bound

end PaleyCompression
