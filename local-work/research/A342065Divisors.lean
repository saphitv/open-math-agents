import Mathlib

theorem four_prime_divisors {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (a * b * c * d).divisors.card = 16 := by
  have h₁ : a.Coprime b := (Nat.coprime_primes ha hb).2 hab.ne
  have h₂ : (a * b).Coprime c := by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_primes ha hc, Nat.coprime_primes hb hc]
    exact ⟨(hab.trans hbc).ne, hbc.ne⟩
  have h₃ : (a * b * c).Coprime d := by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_primes ha hd, Nat.coprime_primes hb hd,
      Nat.coprime_primes hc hd]
    exact ⟨⟨((hab.trans hbc).trans hcd).ne, (hbc.trans hcd).ne⟩, hcd.ne⟩
  rw [h₃.card_divisors_mul, h₂.card_divisors_mul, h₁.card_divisors_mul]
  simp [ha.divisors, hb.divisors, hc.divisors, hd.divisors, Ne.symm ha.ne_one,
    Ne.symm hb.ne_one, Ne.symm hc.ne_one, Ne.symm hd.ne_one]
