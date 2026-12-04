import OMAReductions.R_Erdos39_erdos_39_R3

-- Step Erdos39.erdos_39.R3.H2: hypothesis H2 of reduction Erdos39.erdos_39.R3
-- Credit: @saphitv
-- H2 := ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧ ∀ k : ℕ, 2 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →     N ^ (k - 2) ≤ C ^ (2 * k) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * k)

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3.H2 := by
  sorry

