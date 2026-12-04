import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3: hypothesis H3 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1
-- Credit: @saphitv
-- H3 := ∀ (k : ℕ), 8 ≤ k → k ≤ 9 → ∀ (w : Fin k → ℕ),     (∀ i : Fin k, 0 < w i) →     StrictMono w →     Finset.univ.gcd w = 1 →     (∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) →     (∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i : Fin k, j ∣ w i) →     (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin k => q ∣ w i)).card ≤ k - 3) →     (∀ q : ℕ, Nat.Prime q → 7 ≤ q → (Finset.univ.filter (fun i : Fin k => q ∣ w i)).card ≤ k - 4) →     (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →     (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose (k + 1) 2) ^ (k - 1) →     ∃ t : ℝ, t ≥ 0 ∧       ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1.H3 := by
  sorry

