import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R3

-- Step Erdos78.erdos_78.variants.cohen.R3.H2: hypothesis H2 of reduction Erdos78.erdos_78.variants.cohen.R3
-- Credit: @saphitv
-- H2 := ∃ C : ℕ, 0 < C ∧ ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧     ∀ᶠ n in atTop,       Erdos78.NoHomogeneousSet (Erdos78.explicitGraph adj n) (2 ^ (Nat.log 3 (Nat.log 3 n) ^ C))

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_cohen_R3.H2 := by
  sorry

