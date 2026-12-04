import Mathlib

namespace MO385398

/-- The Vandermonde determinant on the integer points (1,\ldots,n). -/
theorem det_vandermonde_grid (n : ℕ) :
    (Matrix.vandermonde (fun i : Fin n => (i.val : ℤ) + 1)).det =
      ∏ i : Fin n, (i.val.factorial : ℤ) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Matrix.det_vandermonde_add, Matrix.det_vandermonde_id_eq_superFactorial]
    exact_mod_cast (Fin.prod_univ_eq_prod_range Nat.factorial (k + 1)).trans
      (Nat.prod_range_succ_factorial k) |>.symm

theorem factorial_product_pos (n : ℕ) : 0 < ∏ i : Fin n, (i.val.factorial : ℤ) := by
  exact Finset.prod_pos (fun i _ => by exact_mod_cast Nat.factorial_pos i.val)

theorem factorial_product_ne_zero (n : ℕ) : (∏ i : Fin n, (i.val.factorial : ℤ)) ≠ 0 :=
  (factorial_product_pos n).ne'

theorem det_vandermonde_grid_pos (n : ℕ) :
    0 < (Matrix.vandermonde (fun i : Fin n => (i.val : ℤ) + 1)).det := by
  rw [det_vandermonde_grid]
  exact factorial_product_pos n

theorem det_vandermonde_grid_ne_zero (n : ℕ) :
    (Matrix.vandermonde (fun i : Fin n => (i.val : ℤ) + 1)).det ≠ 0 :=
  (det_vandermonde_grid_pos n).ne'

end MO385398
