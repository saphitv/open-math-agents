import OMAStatements.S_oeis_a374167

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
  · apply occurs_of_prime_values (p := 47) (by decide) (by decide)
    · intro b hb hb'
      interval_cases b <;> decide
    · decide
  · apply occurs_of_prime_values (p := 151) (by decide) (by decide)
    · intro b hb hb'
      interval_cases b <;> decide
    · decide

end OMA.S_oeis_a374167
