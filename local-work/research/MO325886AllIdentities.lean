import Mathlib

/-!
# Hucht's conjectures for a Cauchy-type determinant

Source: https://mathoverflow.net/questions/325886
Credit: @saphitv

The source uses the real nome `q = exp(-πρ)` for a positive aspect ratio
`ρ`, so `0 < q < 1`. Each infinite determinant is the limit of
the displayed finite determinants as the matrix size tends to infinity.
The index `k : ℕ` in each product represents the source index `k + 1`.
-/

namespace OMA.S_mo_325886

open Filter Matrix

/-- The coefficient of the nome power at the source's positive indices m and n. -/
noncomputable def coefficient (m n : ℝ) : ℝ :=
  (2 / Real.pi) * (Real.Gamma (m - 1/2) * Real.Gamma (n + 1/2) /
    (Real.Gamma m * Real.Gamma n)) *
  ((m - 3/4) / ((m - 3/4)^2 - (n - 1/4)^2))

/-- The source's leading size-M matrix with indices shifted from one to zero. -/
noncomputable def X (M : ℕ) (q : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun i j => coefficient ((i.val : ℝ) + 1) ((j.val : ℝ) + 1) * q^(i.val + j.val + 1)

theorem main : ∀ q : ℝ, 0 < q → q < 1 →
    (∃ L : ℝ,
      HasProd (fun k : ℕ => ((1 - q^(2*(k+1)))^(1/4 : ℝ))⁻¹) L ∧
      Tendsto (fun M => (1 + (X M q)ᵀ * X M q).det) atTop (nhds L)) ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∃ L : ℝ,
      HasProd (fun k : ℕ => Real.sqrt (1 - s*q^(2*k+1)) /
        (1 - q^(2*(k+1)))^(1/8 : ℝ)) L ∧
      Tendsto (fun M => (1 + s • X M q).det) atTop (nhds L) ∧
      Tendsto (fun M => (1 - s • X M (-q)).det) atTop (nhds L)) ∧
    (∃ L : ℝ,
      HasProd (fun k : ℕ => Real.sqrt (1 - q^(4*k+2)) /
        (1 - q^(2*(k+1)))^(1/4 : ℝ)) L ∧
      HasProd (fun k : ℕ => ((1 - q^(2*(k+1)))^(((-1 : ℝ)^(k+1))/4))⁻¹) L ∧
      Tendsto (fun M => (1 - (X M q)^2).det) atTop (nhds L)) := by
  sorry

end OMA.S_mo_325886
