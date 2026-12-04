import Mathlib

/-!
# OEIS A374167: every integer > 1 appears

Source: https://oeis.org/A374167

Credit: @max-otc

a(n) is the largest k such that the binary representation of prime(n), read as a base-b numeral, is prime for every b in 2..k. Offset is 1, with prime(1) = 2.
Conjecture: every integer m > 1 equals a(n) for some n ≥ 1.
Convention: a(n) is (least b ≥ 2 where the value is not prime) minus 1. That least b exists and is at most prime(n)+2, because b = prime(n)+2 gives a composite value divisible by prime(n).
-/

namespace OMA.S_oeis_a374167

/-- Value of the binary digits of the n-th prime (1-indexed) read in base b. -/
noncomputable def val (n b : ℕ) : ℕ := Nat.ofDigits b (Nat.digits 2 (Nat.nth Nat.Prime (n - 1)))

/-- a(n): one less than the least base b ≥ 2 where the value is not prime. -/
noncomputable def a (n : ℕ) : ℕ := sInf {b : ℕ | 2 ≤ b ∧ ¬ (val n b).Prime} - 1


end OMA.S_oeis_a374167


namespace OMA.S_oeis_a374167

/-- A prime provides an occurrence of `m` if its binary digits give primes up to base `m`
and a nonprime at base `m + 1`. -/
theorem occurs_of_prime_values {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hprime : ∀ b : ℕ, 2 ≤ b → b ≤ m → (Nat.ofDigits b (Nat.digits 2 p)).Prime)
    (hstop : ¬ (Nat.ofDigits (m + 1) (Nat.digits 2 p)).Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨k, _, hk⟩ := Nat.exists_lt_card_nth_eq hp
  have heval (b : ℕ) : val (k + 1) b = Nat.ofDigits b (Nat.digits 2 p) := by
    simp [val, hk]
  have hleast : IsLeast {b : ℕ | 2 ≤ b ∧ ¬ (val (k + 1) b).Prime} (m + 1) := by
    constructor
    · exact ⟨by omega, by simpa only [heval] using hstop⟩
    · intro b hb
      change 2 ≤ b ∧ ¬ (val (k + 1) b).Prime at hb
      by_contra! hlt
      exact hb.2 (by simpa only [heval] using hprime b hb.1 (by omega))
  exact ⟨k + 1, by omega, by rw [a, hleast.csInf_eq, Nat.add_sub_cancel]⟩

/-- Every integer from `2` to `5` occurs in A374167. -/
theorem occurs_two_to_five {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  interval_cases m
  · apply occurs_of_prime_values (p := 3) (by decide) (by decide)
    · intro b hb hb'
      interval_cases b <;> decide
    · decide
  · apply occurs_of_prime_values (p := 2) (by decide) (by decide)
    · intro b hb hb'
      interval_cases b <;> decide
    · decide
  · apply occurs_of_prime_values (p := 47) (by decide) (by norm_num)
    · intro b hb hb'
      interval_cases b
      · change Nat.Prime 47; norm_num
      · change Nat.Prime 283; norm_num
      · change Nat.Prime 1109; norm_num
    · change ¬ Nat.Prime 3281
      exact Nat.not_prime_mul (a := 17) (b := 193) (by decide) (by decide)
  · apply occurs_of_prime_values (p := 151) (by decide) (by norm_num)
    · intro b hb hb'
      interval_cases b
      · change Nat.Prime 151; norm_num
      · change Nat.Prime 2281; norm_num
      · change Nat.Prime 16661; norm_num
      · change Nat.Prime 78781; norm_num
    · change ¬ Nat.Prime 281275
      exact Nat.not_prime_mul (a := 5) (b := 56255) (by decide) (by decide)

end OMA.S_oeis_a374167

#print axioms OMA.S_oeis_a374167.occurs_two_to_five
