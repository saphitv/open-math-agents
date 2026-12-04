import Mathlib

namespace BSD5077

open Polynomial

/-- The denominator in the duplication formula has no rational zero. -/
theorem duplicationDenominator_ne_zero (x : ℚ) : 4*x^3 - 28*x + 25 ≠ 0 := by
  intro hx
  let p : ℤ[X] := X^3 - 112*X + 400
  have hp : p.Monic := by dsimp [p]; monicity!
  have he : (4*x)^3 - 112*(4*x) + 400 = 0 := by linarith only [hx]
  have hr : aeval (4*x) p = 0 := by simpa [p, map_ofNat] using he
  obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic hp hr
  change (z : ℚ) = 4*x at hz
  rw [← hz] at he
  have hi : z^3 - 112*z + 400 = 0 := by exact_mod_cast he
  have hm : (z : ZMod 3)^3 - 112*(z : ZMod 3) + 400 = 0 := by
    simpa using congrArg (Int.castRingHom (ZMod 3)) hi
  exact (by decide : ∀ y : ZMod 3, y^3 - 112*y + 400 ≠ 0) z hm

/-- The seven indicated integers cannot be the x-coordinate of a rational double. -/
theorem duplicationQuartic_ne (t : ℤ) (ht : t ∈ ({0, 1, 2, 3, -1, -3, 4} : Finset ℤ))
    (x : ℚ) : x^4 + 14*x^2 - 50*x + 49 ≠ (t : ℚ)*(4*x^3 - 28*x + 25) := by
  intro hx
  let p : ℤ[X] := X^4 + 14*X^2 - 50*X + 49 - C t*(4*X^3 - 28*X + 25)
  have hp : p.Monic := by dsimp [p]; monicity!
  have hr : aeval x p = 0 := by simp [p, map_ofNat, hx]
  obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic hp hr
  change (z : ℚ) = x at hz
  subst x
  have hi : z^4 + 14*z^2 - 50*z + 49 = t*(4*z^3 - 28*z + 25) := by exact_mod_cast hx
  have obstruct (n : ℕ) (h : ∀ y : ZMod n,
      y^4 + 14*y^2 - 50*y + 49 ≠ (t : ZMod n)*(4*y^3 - 28*y + 25)) : False := by
    apply h z
    simpa using congrArg (Int.castRingHom (ZMod n)) hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact obstruct 5 (by decide) | exact obstruct 7 (by decide)

end BSD5077
