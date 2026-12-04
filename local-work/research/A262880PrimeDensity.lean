import A262880CubicEnergy
import A262880ZeroResidueDensity

namespace OMA.A262880PrimeDensity

open OMA.A262880ZeroResidueDensity OMA.A262880CubicEnergy

/-- At an odd prime with unit cube weights, the square-plus-three-cube
count at a nonzero residue has squared deviation at most `10368 p^3`.
The implied relative error is summable over good primes. -/
theorem prime_bias_sq_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (b c t : ZMod p) (hb : b ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0) :
    bias b c t ^ 2 ≤ 10368 * (p : ℤ) ^ 3 := by
  have hp₂ : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp₂' : (2 : ℤ) ≤ p := by exact_mod_cast hp₂
  have hd : 0 < (p : ℤ) - 1 := by omega
  have heR : (cubicEnergy b c : ℝ) ≤ (p : ℝ) ^ 5 + 1728 * (p : ℝ) ^ 3 := by
    simpa only [cubicEnergy_eq, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] using
      cubic_triple_energy_le b c hb hc
  have he : cubicEnergy b c ≤ (p : ℤ) ^ 5 + 1728 * (p : ℤ) ^ 3 := by exact_mod_cast heR
  have hr : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hm := bias_second_moment hr b c
  have hpoint := pointwise_bias_sq_le_second_moment b c t ht
  rw [ZMod.card] at hm hpoint
  rw [Int.natCast_sub (by omega : 1 ≤ p), Int.natCast_one] at hpoint
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    _ ≤ 3 * ∑ x : ZMod p, bias b c x ^ 2 := hpoint
    _ = 3 * ((p : ℤ) * cubicEnergy b c - (p : ℤ) ^ 6) := by rw [hm]
    _ ≤ 3 * ((p : ℤ) * ((p : ℤ) ^ 5 + 1728 * (p : ℤ) ^ 3) - (p : ℤ) ^ 6) := by
      gcongr
    _ = 5184 * (p : ℤ) ^ 4 := by ring
    _ ≤ _ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp₂') (show (0 : ℤ) ≤ (p : ℤ) ^ 3 by positivity)]

#print axioms prime_bias_sq_le

end OMA.A262880PrimeDensity
