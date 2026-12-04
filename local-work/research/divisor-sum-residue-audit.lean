import Mathlib

namespace OMA.DivisorSumResidue

open ArithmeticFunction

private theorem sigma_dvd_of_pairs {m N : ℕ} {r : ZMod N} (hm0 : m ≠ 0)
    (hcast : (m : ZMod N) = r)
    (cancelPair : ∀ a b : ZMod N, a * b = r → a + b = 0)
    (noSquare : ∀ a : ZMod N, a * a ≠ r) :
    N ∣ sigma 1 m := by
  have hmul (d : ℕ) (hd : d ∈ m.divisors) : d * (m / d) = m :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hmem (d : ℕ) (hd : d ∈ m.divisors) : m / d ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0⟩
  apply (ZMod.natCast_eq_zero_iff _ N).mp
  rw [sigma_one_apply, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ ↦ m / d) ?_ ?_ hmem ?_
  · intro d hd
    apply cancelPair
    rw [← Nat.cast_mul, hmul d hd, hcast]
  · intro d hd _ he
    have h := hmul d hd
    rw [he] at h
    apply noSquare (d : ZMod N)
    rw [← Nat.cast_mul, h, hcast]
  · intro d hd
    have h := hmul d hd
    have hd' : 0 < m / d := Nat.pos_of_ne_zero (by
      intro h0
      simp [h0] at h
      exact hm0 h.symm)
    calc
      m / (m / d) = (d * (m / d)) / (m / d) := congrArg (· / (m / d)) h.symm
      _ = d := Nat.mul_div_cancel d hd'

/-- When m is three modulo four, complementary divisors cancel modulo four. -/
theorem four_dvd_sigma_one {m : ℕ} (hm : m % 4 = 3) :
    4 ∣ sigma 1 m := by
  apply sigma_dvd_of_pairs (r := (3 : ZMod 4)) (by omega)
  · rw [← ZMod.natCast_mod m 4, hm] <;> norm_num
  · decide
  · decide

/-- Complementary divisors also cancel modulo eight when m is seven modulo eight. -/
theorem eight_dvd_sigma_one {m : ℕ} (hm : m % 8 = 7) :
    8 ∣ sigma 1 m := by
  apply sigma_dvd_of_pairs (r := (7 : ZMod 8)) (by omega)
  · rw [← ZMod.natCast_mod m 8, hm] <;> norm_num
  · decide
  · decide

/-- In the target equality with k congruent to three modulo four, the
prime p must also be congruent to three modulo four. -/
theorem prime_mod_four_of_sigma_eq {p k : ℕ} (hp : p.Prime) (hk : k % 4 = 3)
    (heq : sigma 1 (2 * p + 1) = p * k + 3) :
    p % 4 = 3 := by
  rcases hp.eq_two_or_odd with rfl | hp'
  · have hs : sigma 1 5 = 6 := by
      rw [show (5 : ℕ) = 5 ^ 1 by decide, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] <;> decide
    change sigma 1 5 = 2 * k + 3 at heq
    omega
  · have hm : (2 * p + 1) % 4 = 3 := by omega
    have hs := Nat.dvd_iff_mod_eq_zero.mp (four_dvd_sigma_one hm)
    rw [heq, Nat.add_mod, Nat.mul_mod, hk] at hs
    omega

/-- Any solution of the target equality satisfies a stronger mod-eight
constraint, coming from the divisor involution at the next modulus. -/
theorem prod_mod_eight_of_sigma_eq {p k : ℕ} (hp : p.Prime) (hk : k % 4 = 3)
    (heq : sigma 1 (2 * p + 1) = p * k + 3) :
    p * k % 8 = 5 := by
  have hp4 := prime_mod_four_of_sigma_eq hp hk heq
  have hm : (2 * p + 1) % 8 = 7 := by omega
  have hs := Nat.dvd_iff_mod_eq_zero.mp (eight_dvd_sigma_one hm)
  rw [heq, Nat.add_mod] at hs
  omega

end OMA.DivisorSumResidue
#print axioms OMA.DivisorSumResidue.four_dvd_sigma_one
#print axioms OMA.DivisorSumResidue.eight_dvd_sigma_one
#print axioms OMA.DivisorSumResidue.prime_mod_four_of_sigma_eq
#print axioms OMA.DivisorSumResidue.prod_mod_eight_of_sigma_eq
