import Mathlib
namespace OMA.S_mo_452479
open MeasureTheory
lemma sector_integral :
    (∫ t : ℝ in 0..1, (1 / 2 : ℝ) * (4*t*(1-t)) ^ (-2 / 3 : ℝ)) =
      Real.Gamma (1/3)^2 / (2^(7/3 : ℝ) * Real.Gamma (2/3)) := by
  let u : ℝ := 1/3
  have hu : 0 < (u : ℂ).re := by norm_num [u]
  have beta_eq : (∫ t : ℝ in 0..1, t^(u-1) * (1-t)^(u-1)) =
      Real.Gamma u ^ 2 / Real.Gamma (u+u) := by
    apply Complex.ofReal_injective
    calc
      _ = (∫ t : ℝ in 0..1, ((t^(u-1) * (1-t)^(u-1) : ℝ) : ℂ)) := by
        rw [intervalIntegral.integral_ofReal]
      _ = Complex.betaIntegral (u : ℂ) u := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp only
        rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1, Complex.ofReal_cpow (sub_nonneg.mpr ht.2)]
        push_cast
        <;> rfl
      _ = _ := by
        rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hu, ← Complex.ofReal_add,
          Complex.Gamma_ofReal, Complex.Gamma_ofReal]
        push_cast
        ring
  have factor : (1/2 : ℝ) * 4^(-2/3 : ℝ) = 1 / 2^(7/3 : ℝ) := by
    rw [show (4 : ℝ) = 2^(2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    rw [show (2 : ℝ)*(-2/3) = -(4/3) by norm_num, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rw [show (7/3 : ℝ) = 1+4/3 by norm_num, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
    ring
  calc
    _ = ∫ t : ℝ in 0..1, ((1/2 : ℝ) * 4^(-2/3 : ℝ)) * (t^(u-1) * (1-t)^(u-1)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      dsimp only
      rw [Real.mul_rpow (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2),
        Real.mul_rpow (by norm_num) ht.1, show u - 1 = -2/3 by norm_num [u]]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, beta_eq, factor, show u+u = 2/3 by norm_num [u]]
      dsimp [u]
      ring
#print axioms sector_integral
end OMA.S_mo_452479
