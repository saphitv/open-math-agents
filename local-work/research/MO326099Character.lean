import Mathlib

open Finset
open scoped BigOperators

namespace GcdFourier

theorem character_sum (q h : ℕ) (hq : 0 < q) (hh : h ∈ Finset.Icc 1 q) :
    (∑ d ∈ Finset.Icc 1 q,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * (h : ℂ) / (q : ℂ)))) =
      if h = q then (q : ℂ) else 0 := by
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  have term (d : ℕ) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * (h : ℂ) / (q : ℂ))) =
        (ζ ^ h) ^ d := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [term]
  by_cases heq : h = q
  · subst h
    simp [hζ.pow_eq_one, Nat.card_Icc]
  · obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hh
    have hne : ζ ^ h ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (lt_of_le_of_ne hle heq)
    have hperiod : (ζ ^ h) ^ q = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [if_neg heq, ← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico hne (Nat.le_add_left 1 q)]
    simp [pow_succ, hperiod]

end GcdFourier
