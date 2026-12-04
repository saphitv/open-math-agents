import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

-- Step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R3.H1: hypothesis H1 of reduction Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R3
-- Credit: @saphitv
-- H1 := ∀ (P : Type) [Finite P] [PartialOrder P]     (not_total : ¬ Std.Total (α := P) (· ≤ ·))     (prime : ∀ M : Set P,       (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →       M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a)     (thin : ∀ x : P, Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)     (total_ext : Set <| OrderHom P ℕ)     (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),     ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)       ∈ Set.Icc (1/3) (2/3)

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3.H1 := by
  sorry

