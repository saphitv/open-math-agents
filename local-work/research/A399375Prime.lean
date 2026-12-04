import OMAStatements.S_oeis_a399375

open OMA.S_oeis_a399375

namespace PrimeShiftWork

theorem shift_prime {p : ℕ} (hp : p.Prime) : A003961 p = nextPrime p := by
  simp [A003961, Nat.primeFactorsList_prime hp]

theorem nextPrime_nth (i : ℕ) :
    nextPrime (Nat.nth Nat.Prime i) = Nat.nth Nat.Prime (i + 1) := by
  let p := Nat.nth Nat.Prime i
  have hnext : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
    Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  have hlt : p < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  apply le_antisymm
  · exact Nat.find_min' (Nat.exists_infinite_primes (p + 1))
      ⟨hlt, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
  · by_contra! h
    exact (Nat.not_succ_le_self p) (hnext.1.trans (Nat.le_nth_of_lt_nth_succ h hnext.2))

theorem iterate_two (i : ℕ) : A003961^[i] 2 = Nat.nth Nat.Prime i := by
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two.symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, shift_prime
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i), nextPrime_nth]

theorem orbit_two_iff {n : ℕ} : (∃ i : ℕ, A003961^[i] 2 = n) ↔ n.Prime := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [iterate_two]
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  · intro hp
    exact ⟨Nat.count Nat.Prime n, (iterate_two _).trans (Nat.nth_count hp)⟩

theorem iterate_one (i : ℕ) : A003961^[i] 1 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Function.iterate_succ_apply', ih, A003961]

theorem normal_mem {n : ℕ} (hn : 0 < n) :
    0 < A348717 n ∧ ∃ i : ℕ, A003961^[i] (A348717 n) = n :=
  Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ ∃ i : ℕ, A003961^[i] k = n}) ⟨n, hn, 0, rfl⟩

theorem normal_two_iff {n : ℕ} (hn : 0 < n) : A348717 n = 2 ↔ n.Prime := by
  constructor
  · intro h
    exact orbit_two_iff.mp (h ▸ (normal_mem hn).2)
  · intro hp
    have hle : A348717 n ≤ 2 :=
      Nat.sInf_le (s := {k : ℕ | 0 < k ∧ ∃ i : ℕ, A003961^[i] k = n})
        ⟨by decide, orbit_two_iff.mpr hp⟩
    obtain ⟨hpos, i, hi⟩ := normal_mem hn
    have hne : A348717 n ≠ 1 := by
      intro h
      rw [h, iterate_one] at hi
      exact hp.ne_one hi.symm
    omega

theorem normal_one : A348717 1 = 1 := by
  have hle : A348717 1 ≤ 1 :=
    Nat.sInf_le (s := {k : ℕ | 0 < k ∧ ∃ i : ℕ, A003961^[i] k = 1}) ⟨by decide, 0, rfl⟩
  have hpos := (normal_mem (n := 1) (by decide)).1
  omega

end PrimeShiftWork
