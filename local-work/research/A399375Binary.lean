import OMAStatements.S_oeis_a399375

namespace PrimeShiftWork

open OMA.S_oeis_a399375

private theorem tree_shift_ge {n : ℕ} (hn : 0 < n) : n ≤ A003961 n := by
  have h := List.prod_map_le_prod_map₀ (s := n.primeFactorsList) id nextPrime
    (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_of_lt (Nat.find_spec
      (Nat.exists_infinite_primes (p + 1))).1)
  simpa [A003961, Nat.prod_primeFactorsList hn.ne'] using h

theorem tree_two_le {k : ℕ} (hk : 0 < k) : 2 ≤ A163511 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [A163511]
    split
    · omega
    · have ht := ih (k / 2) (by omega) (by omega)
      split
      · omega
      · exact ht.trans (tree_shift_ge (by omega))

theorem tree_pos (k : ℕ) : 0 < A163511 k := by
  cases k with
  | zero => simp [A163511]
  | succ k => exact lt_of_lt_of_le (by decide : 0 < 2) (tree_two_le (Nat.succ_pos k))

theorem tree_prime_iff (hshift : ∀ n, (A003961 n).Prime ↔ n.Prime)
    {k : ℕ} (hk : 0 < k) : (A163511 k).Prime ↔ ∃ p : ℕ, mersenne p = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k ≤ 1
    · have heq : k = 1 := by omega
      subst k
      constructor
      · exact fun _ => ⟨1, rfl⟩
      · exact fun _ => by simpa [A163511] using Nat.prime_two
    have hhalf : 0 < k / 2 := by omega
    rw [A163511, if_neg hsmall]
    by_cases heven : k % 2 = 0
    · rw [if_pos heven]
      have ht := tree_two_le hhalf
      constructor
      · intro hprime
        rcases Nat.prime_mul_iff.mp hprime with h | h <;> omega
      · rintro ⟨p, rfl⟩
        have hopen := mersenne_odd.mpr ((mersenne_pos.mp hk).ne')
        obtain ⟨t, htodd⟩ := hopen
        omega
    · rw [if_neg heven, hshift, ih (k / 2) (by omega) hhalf]
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨p + 1, by rw [mersenne_succ, hp]; omega⟩
      · rintro ⟨p, hp⟩
        cases p with
        | zero => simp at hp; omega
        | succ p =>
          rw [mersenne_succ] at hp
          exact ⟨p, by omega⟩

end PrimeShiftWork
