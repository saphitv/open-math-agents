import OMAReductions.R_mo_514243_R1

-- Step mo-514243.R1.H2: hypothesis H2 of reduction mo-514243.R1
-- Credit: @saphitv
-- H2 := ∀ R : ℕ, 3 ≤ R → R % 2 = 1 → ∀ κ : ℕ → ℕ,   (∀ r, 2 ≤ r → r ≤ R → κ r ≤ r - 1) →   (∀ r, 2 ≤ r → r < R → κ (r + 1) ≤ κ r ∨ (κ r = r - 1 ∧ κ (r + 1) = r)) →   κ R + κ (R - 1) + 3 ≤ R →   ((R - 1).choose (κ R + 1) : ℤ) + R - 1 ≤ ∑ s ∈ Finset.range (κ R - 1 + 1), ((R - 1).choose s : ℤ) →   (∑ r ∈ Finset.Icc 2 R, ((∑ s ∈ Finset.range (κ r + 1), (r.choose s : ℤ)) - 2 ^ (r - 1))) ≠ 0

theorem OMA.solution : OMA.R_mo_514243_R1.H2 := by
  sorry

