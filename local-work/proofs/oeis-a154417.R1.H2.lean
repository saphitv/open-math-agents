import OMAReductions.R_oeis_a154417_R1

-- Step oeis-a154417.R1.H2: hypothesis H2 of reduction oeis-a154417.R1
-- Credit: @saphitv
-- H2 := ∀ n : ℕ, 300 < n →     (5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 0 < s ∧ 0 < t ∧     p + Nat.fib s + Nat.fib (3 * t) / 2 = n)

theorem OMA.solution : OMA.R_oeis_a154417_R1.H2 := by
  sorry

