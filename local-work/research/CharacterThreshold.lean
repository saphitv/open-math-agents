import Mathlib

open Filter Asymptotics

namespace OMA.CharacterThreshold

/-- A polynomial bound on centralizer size makes the proposed threshold
eventually smaller than the value 1 of the trivial character. -/
theorem polynomial_threshold (p δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ c : ℝ, c ≤ x ^ p →
      Real.sqrt c * Real.exp (-δ * Real.sqrt x) < 1 := by
  have h := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound
    (show 0 < δ / (|p| + 1) by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1 c hc
  have xpos : 0 < x := by linarith
  have xs : 0 < Real.sqrt x := Real.sqrt_pos.2 xpos
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hx1.le), abs_of_nonneg (Real.rpow_nonneg xpos.le _)] at hx
  rw [← Real.sqrt_eq_rpow] at hx
  have le₁ := mul_le_mul_of_nonneg_right (le_abs_self p) (Real.log_nonneg hx1.le)
  have le₂ := mul_le_mul_of_nonneg_left hx (abs_nonneg p)
  have he : |p| * (δ / (|p| + 1) * Real.sqrt x) < δ * Real.sqrt x := by
    rw [← mul_assoc, mul_comm |p|, div_mul_eq_mul_div]
    apply mul_lt_mul_of_pos_right _ xs
    apply (div_lt_iff₀ (by positivity : 0 < |p| + 1)).2
    nlinarith
  have expo : p * Real.log x < δ * Real.sqrt x := le₁.trans_lt (le₂.trans_lt he)
  have hc' : Real.sqrt c ≤ Real.exp (p * Real.log x / 2) := by
    refine (Real.sqrt_le_sqrt hc).trans_eq ?_
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos xpos, Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp]
    congr 1
    ring
  calc
    _ ≤ Real.exp (p * Real.log x / 2) * Real.exp (-δ * Real.sqrt x) :=
      mul_le_mul_of_nonneg_right hc' (Real.exp_pos _).le
    _ = Real.exp (p * Real.log x / 2 + -δ * Real.sqrt x) := (Real.exp_add _ _).symm
    _ < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos hd xs])

theorem polynomial_threshold_nat (p δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, c ≤ (n : ℝ) ^ p →
      Real.sqrt c * Real.exp (-δ * Real.sqrt (n : ℝ)) < 1 :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (polynomial_threshold p δ hd)

end OMA.CharacterThreshold

#print axioms OMA.CharacterThreshold.polynomial_threshold
#print axioms OMA.CharacterThreshold.polynomial_threshold_nat
