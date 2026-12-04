import Mathlib

namespace OMA.TotientLargeMultiplier

/-- A prime divisor of an integer cannot divide the next integer. -/
private theorem not_dvd_succ_of_prime_dvd {q n : ℕ} (hq : q.Prime) (hqn : q ∣ n) :
    ¬ q ∣ n + 1 := fun h => hq.not_dvd_one ((Nat.dvd_add_iff_right hqn).2 h)

/-- A number whose totient divides its successor is squarefree and no
prime in its support divides another prime of the support minus one. -/
theorem squarefree_and_support {n : ℕ} (h : n.totient ∣ n + 1) :
    Squarefree n ∧
      ∀ q r : ℕ, q.Prime → r.Prime → q ∣ n → r ∣ n → ¬ q ∣ r - 1 := by
  constructor
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hsq
    have hqφ : q ∣ n.totient := by
      apply dvd_trans _ (Nat.totient_dvd_of_dvd hsq)
      rw [← pow_two, Nat.totient_prime_pow_succ hq 1, pow_one]
      exact dvd_mul_right _ _
    exact not_dvd_succ_of_prime_dvd hq (dvd_trans (dvd_mul_right q q) hsq) (dvd_trans hqφ h)
  · intro q r hq hr hqn hrn hqr
    rw [← Nat.totient_prime hr] at hqr
    exact not_dvd_succ_of_prime_dvd hq hqn (hqr.trans ((Nat.totient_dvd_of_dvd hrn).trans h))

/-- Each distinct prime factor of an odd integer contributes a factor of
two to its totient. -/
theorem two_pow_support_dvd_totient {n : ℕ} (ho : n % 2 = 1) :
    2 ^ n.primeFactors.card ∣ n.totient := by
  have hprod : (∏ _q ∈ n.primeFactors, (2 : ℕ)) ∣
      ∏ q ∈ n.primeFactors, (q - 1) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ ?_
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hne : q ≠ 2 := by
      rintro rfl
      have hd := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_of_mem_primeFactors hq)
      omega
    have hmod := hprime.eq_two_or_odd.resolve_left hne
    exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  rw [Finset.prod_const] at hprod
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right hprod _

/-- Necessary support and 2-adic restrictions for a counterexample to H2. -/
theorem necessary_conditions {p c : ℕ} (hp : p.Prime) (hc : 4 ≤ c)
    (heq : p - 1 = (p - 2).totient * c) :
    Squarefree (p - 2) ∧
      (∀ q r : ℕ, q.Prime → r.Prime → q ∣ p - 2 → r ∣ p - 2 → ¬ q ∣ r - 1) ∧
      2 ^ (p - 2).primeFactors.card ∣ p - 1 := by
  have hne : p ≠ 2 := by
    rintro rfl
    norm_num at heq
  have hpt := hp.two_le
  have hpo := hp.eq_two_or_odd.resolve_left hne
  have hd : (p - 2).totient ∣ p - 1 := ⟨c, heq⟩
  have hs := squarefree_and_support
    (n := p - 2) (by rwa [show p - 2 + 1 = p - 1 by omega])
  exact ⟨hs.1, hs.2, (two_pow_support_dvd_totient (by omega)).trans hd⟩

end OMA.TotientLargeMultiplier
#print axioms OMA.TotientLargeMultiplier.squarefree_and_support
#print axioms OMA.TotientLargeMultiplier.two_pow_support_dvd_totient
#print axioms OMA.TotientLargeMultiplier.necessary_conditions
