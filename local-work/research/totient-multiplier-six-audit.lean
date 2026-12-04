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

private theorem prime_product_lower_bound {s : Finset ℕ} {k : ℕ}
    (hs : ∀ q ∈ s, 5 ≤ q) (hk : s.card ≤ k) :
    (4 / 5 : ℚ) ^ k ≤ ∏ q ∈ s, (1 - (q : ℚ)⁻¹) := by
  calc
    (4 / 5 : ℚ) ^ k ≤ (4 / 5 : ℚ) ^ s.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ = ∏ _q ∈ s, (4 / 5 : ℚ) := by rw [Finset.prod_const]
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun _ _ => by norm_num) ?_
      intro q hq
      have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hs q hq
      have hq₀ : (0 : ℚ) < q := by linarith
      have hi : (q : ℚ)⁻¹ ≤ 1 / 5 := by
        rw [← one_div]
        exact (div_le_div_iff_of_pos_left (by norm_num) hq₀ (by norm_num)).mpr hq'
      linarith

/-- A counterexample at multiplier at least four has at least six
distinct prime factors in the argument of the totient. -/
theorem six_prime_factors {p c : ℕ} (hp : p.Prime) (hc : 4 ≤ c)
    (heq : p - 1 = (p - 2).totient * c) :
    6 ≤ (p - 2).primeFactors.card := by
  have hne : p ≠ 2 := by
    rintro rfl
    norm_num at heq
  have hpt := hp.two_le
  have hpo := hp.eq_two_or_odd.resolve_left hne
  have hp13 : 13 ≤ p := by
    by_contra! h
    have hsmall : ∀ i : Fin 13, Nat.Prime i.val → 3 ≤ i.val →
        i.val - 1 < (i.val - 2).totient * 4 := by decide
    have hlt := hsmall ⟨p, h⟩ hp (by omega)
    have hle := Nat.mul_le_mul_left ((p - 2).totient) hc
    omega
  let n := p - 2
  have hn : 11 ≤ n := by dsimp [n]; omega
  have hno : n % 2 = 1 := by dsimp [n]; omega
  change 6 ≤ n.primeFactors.card
  by_contra! hcard
  let s := n.primeFactors
  have h5 : ∀ q ∈ s, q ≠ 3 → 5 ≤ q := by
    intro q hq hq3
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      have hd := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_of_mem_primeFactors hq)
      omega
    have hqodd := hqprime.eq_two_or_odd.resolve_left hq2
    have hqt := hqprime.two_le
    omega
  have hbound : (512 / 1875 : ℚ) ≤ ∏ q ∈ n.primeFactors, (1 - (q : ℚ)⁻¹) := by
    change _ ≤ ∏ q ∈ s, (1 - (q : ℚ)⁻¹)
    by_cases h3 : 3 ∈ s
    · have htail : (4 / 5 : ℚ) ^ 4 ≤ ∏ q ∈ s.erase 3, (1 - (q : ℚ)⁻¹) := by
        apply prime_product_lower_bound
        · intro q hq
          obtain ⟨hne', hm⟩ := Finset.mem_erase.mp hq
          exact h5 q hm hne'
        · rw [Finset.card_erase_of_mem h3]
          change s.card < 6 at hcard
          omega
      calc
        (512 / 1875 : ℚ) = (1 - (3 : ℚ)⁻¹) * (4 / 5 : ℚ) ^ 4 := by norm_num
        _ ≤ (1 - (3 : ℚ)⁻¹) * ∏ q ∈ s.erase 3, (1 - (q : ℚ)⁻¹) :=
          mul_le_mul_of_nonneg_left htail (by norm_num)
        _ = _ := Finset.mul_prod_erase s _ h3
    · apply le_trans (show (512 / 1875 : ℚ) ≤ (4 / 5 : ℚ) ^ 5 by norm_num)
      apply prime_product_lower_bound
      · intro q hq
        exact h5 q hq (by rintro rfl; exact h3 hq)
      · change s.card < 6 at hcard
        omega
  have hφ := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg n : (0 : ℚ) ≤ n)
  rw [← Nat.totient_eq_mul_prod_factors] at hφ
  have hle : n.totient * 4 ≤ n + 1 := by
    have hmul := Nat.mul_le_mul_left ((p - 2).totient) hc
    rw [← heq] at hmul
    change n.totient * 4 ≤ p - 1 at hmul
    have he : n + 1 = p - 1 := by dsimp [n]; omega
    rwa [he]
  have hle' : (n.totient : ℚ) * 4 ≤ (n : ℚ) + 1 := by exact_mod_cast hle
  have hn' : (11 : ℚ) ≤ n := by exact_mod_cast hn
  linarith

end OMA.TotientLargeMultiplier

#print axioms OMA.TotientLargeMultiplier.six_prime_factors
