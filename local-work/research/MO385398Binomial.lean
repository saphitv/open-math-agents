import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Binomial

open scoped BigOperators

/-- Evaluating the integer binomial basis at arbitrary integer nodes divides the
ordinary Vandermonde determinant by the product of the column factorials. -/
theorem det_choose_mul_factorials_eq_vandermonde {n : ℕ} (x : Fin n → ℤ) :
    (Matrix.of (fun i j : Fin n => Ring.choose (x i) j.val)).det *
        (∏ j : Fin n, (j.val.factorial : ℤ)) =
      (Matrix.vandermonde x).det := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun j => descPochhammer ℤ j.val)
    (fun j => descPochhammer_natDegree ℤ j.val)
    (fun j => monic_descPochhammer ℤ j.val)]
  rw [mul_comm, ← Matrix.det_mul_row]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul]
