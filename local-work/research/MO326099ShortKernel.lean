import Mathlib

open Finset
open scoped BigOperators

namespace GcdFourier

theorem short_kernel (n h : ℕ) (hh : h < n + 1) :
    (∑ d ∈ Finset.range n,
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ))) ^
        ((d + 1) * (h + 1))) = (if h = n then (n + 1 : ℂ) else 0) - 1 := by
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (n + 1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hfull : (∑ d ∈ Finset.range (n + 1), (ζ ^ (h + 1)) ^ d) =
      if h = n then (n + 1 : ℂ) else 0 := by
    by_cases heq : h = n
    · subst h
      simp [hζ.pow_eq_one]
    · have hne : ζ ^ (h + 1) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      have hperiod : (ζ ^ (h + 1)) ^ (n + 1) = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      simp [heq, geom_sum_eq hne, hperiod]
  change (∑ d ∈ Finset.range n, ζ ^ ((d + 1) * (h + 1))) = _
  have term (d : ℕ) : ζ ^ ((d + 1) * (h + 1)) = (ζ ^ (h + 1)) ^ (d + 1) := by
    rw [Nat.mul_comm, pow_mul]
  simp_rw [term]
  apply eq_sub_iff_add_eq.mpr
  rw [← hfull, Finset.sum_range_succ']
  simp

end GcdFourier
