import Mathlib

namespace GcdFourier

/-- Along square moduli, the cubic diagonal values violate every proposed constant at ε = 1/2. -/
theorem cubic_violates (C : ℝ) (B : ℕ) : ∃ q : ℕ, B < q ∧ 0 < q ∧
    C * ((q : ℝ) ^ (2 + (1 / 2 : ℝ)) + (q : ℝ)^2) < (q : ℝ)^3 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 * |C|) ((B : ℝ) + 1))
  have hC : 2 * |C| < (m : ℝ) := (le_max_left ..).trans_lt hm
  have hB : (B : ℝ) + 1 < (m : ℝ) := (le_max_right ..).trans_lt hm
  have hmB : B + 1 < m := by exact_mod_cast hB
  have hm1 : 1 ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have hm0 : 0 < (m : ℝ) := by linarith
  have hmNat : 0 < m := by omega
  refine ⟨m^2, by nlinarith [Nat.one_le_pow 2 m (by omega : 0 < m)], pow_pos hmNat 2, ?_⟩
  push_cast
  rw [← Real.rpow_natCast_mul hm0.le 2 (2 + 1 / 2 : ℝ)]
  norm_num
  have h45 : (m:ℝ)^4 ≤ (m:ℝ)^5 := by
    calc
      (m:ℝ)^4 = (m:ℝ)^4 * 1 := by ring
      _ ≤ (m:ℝ)^4 * m := mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = _ := by ring
  have scale := mul_lt_mul_of_pos_right hC (by positivity : 0 < (m:ℝ)^5)
  calc
    C * ((m:ℝ)^5 + ((m:ℝ)^2)^2) ≤ |C| * ((m:ℝ)^5 + ((m:ℝ)^2)^2) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C| * (2 * (m:ℝ)^5) := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    _ < ((m:ℝ)^2)^3 := by linarith only [scale]

end GcdFourier
