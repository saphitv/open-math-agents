import OMAStatements.S_oeis_a399375

namespace PrimeShiftWork

open OMA.S_oeis_a399375

private theorem nextPrime_is_prime (p : ℕ) : (nextPrime p).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2

theorem shift_positive (n : ℕ) : 0 < A003961 n := by
  apply Nat.pos_of_ne_zero
  apply List.prod_ne_zero
  intro hz
  obtain ⟨p, _, hp⟩ := List.mem_map.mp hz
  exact (nextPrime_is_prime p).ne_zero hp

theorem shift_length (n : ℕ) :
    (A003961 n).primeFactorsList.length = n.primeFactorsList.length := by
  have h : (n.primeFactorsList.map nextPrime).Perm (A003961 n).primeFactorsList := by
    apply Nat.primeFactorsList_unique rfl
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact nextPrime_is_prime p
  simpa using h.length_eq.symm

theorem shift_prime_iff (n : ℕ) : (A003961 n).Prime ↔ n.Prime := by
  rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime,
    ← ArithmeticFunction.cardFactors_eq_one_iff_prime, ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_apply, shift_length]

theorem tree_factor_count (k : ℕ) (hk : 0 < k) :
    (A163511 k).primeFactorsList.length = k.bits.count false + 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · subst k
      rw [A163511]
      norm_num [Nat.primeFactorsList_prime Nat.prime_two]
    have hn : ¬ k ≤ 1 := by omega
    have hd : 0 < k / 2 := by omega
    have hhalf := ih (k / 2) (by omega) hd
    have hne : A163511 (k / 2) ≠ 0 := by
      intro hzero
      simp [hzero] at hhalf
    rw [A163511, if_neg hn]
    split
    next heven =>
      have hbits : k.bits = false :: (k / 2).bits := by
        conv_lhs => rw [show k = 2 * (k / 2) by omega]
        exact Nat.bit0_bits _ hd.ne'
      rw [(Nat.perm_primeFactorsList_mul (by decide : 2 ≠ 0) hne).length_eq,
        List.length_append, Nat.primeFactorsList_prime Nat.prime_two, hhalf, hbits]
      simp [Nat.add_comm]
    next hodd =>
      have hbits : k.bits = true :: (k / 2).bits := by
        conv_lhs => rw [show k = 2 * (k / 2) + 1 by omega]
        exact Nat.bit1_bits _
      simp [shift_length, hhalf, hbits]

theorem tree_factor_count_size (k : ℕ) (hk : 0 < k) :
    (A163511 k).primeFactorsList.length = k.size - k.bits.count true + 1 := by
  have hcounts (l : List Bool) : l.count false + l.count true = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => cases a <;> simp <;> omega
  have h := hcounts k.bits
  rw [Nat.size_eq_bits_len] at h
  rw [tree_factor_count k hk]
  omega

end PrimeShiftWork
