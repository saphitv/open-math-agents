import Mathlib
namespace BSDLowRank
/-- Clearing rational denominators turns a nontrivial quartic square into a
solution forbidden by Fermat's fourth-power descent over the integers. -/
private theorem quartic_obstruction (u v : ℚ) (hu : u ≠ 0) : u^4 + 1 ≠ v^2 := by
  intro h
  have den (q : ℚ) : (q.num : ℚ) = q * q.den :=
    (div_eq_iff (by exact_mod_cast q.den_nz)).mp q.num_div_den
  have hrat :
      ((u.num : ℚ) * v.den)^4 + ((u.den : ℚ) * v.den)^4 =
      ((v.num : ℚ) * (u.den : ℚ)^2 * v.den)^2 := by
    rw [den u, den v]
    linear_combination ((u.den : ℚ) * v.den)^4 * h
  have hint :
      (u.num * (v.den : ℤ))^4 + ((u.den : ℤ) * (v.den : ℤ))^4 =
      (v.num * (u.den : ℤ)^2 * (v.den : ℤ))^2 := by exact_mod_cast hrat
  exact not_fermat_42
    (mul_ne_zero (fun hz => hu (Rat.zero_of_num_zero hz)) (by exact_mod_cast v.den_nz))
    (mul_ne_zero (by exact_mod_cast u.den_nz) (by exact_mod_cast v.den_nz)) hint

/-- Every rational point on this scaled congruent-number curve has ordinate zero. -/
theorem quartic_y_zero (t x y : ℚ) (ht : t ≠ 0)
    (h : y ^ 2 = x ^ 3 - 4 * t ^ 4 * x) : y = 0 := by
  by_contra hy
  have hx : x ≠ 0 := by
    rintro rfl
    simp [hy] at h
  let u := y / (2 * x * t)
  let X := x / t^2
  have hu : u ≠ 0 := div_ne_zero hy (mul_ne_zero (mul_ne_zero (by norm_num) hx) ht)
  have hrel : X * u^2 = X^2/4 - 1 := by
    dsimp [u, X]
    simp only [div_pow, h]
    field_simp
    <;> ring
  apply quartic_obstruction u (X / 2 - u^2) hu
  nlinarith only [hrel]

#print axioms quartic_y_zero
end BSDLowRank
