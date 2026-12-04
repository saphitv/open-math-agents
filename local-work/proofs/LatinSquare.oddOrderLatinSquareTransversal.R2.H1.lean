import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R2

-- Step LatinSquare.oddOrderLatinSquareTransversal.R2.H1: hypothesis H1 of reduction LatinSquare.oddOrderLatinSquareTransversal.R2
-- Credit: @saphitv
-- H1 := ∀ (n : ℕ), Odd n → ∀ L : LatinSquare n,     ¬ (∃ a b : ℕ, a < n ∧ b < n ∧ n = a * b ∧       ∃ (R C S : (Fin a × Fin b) ≃ Fin n) (Q : LatinSquare a)         (B : Fin a → Fin a → LatinSquare b),         ∀ i j u v, L.mat (R (i,u)) (C (j,v)) = S (Q.mat i j, (B i j).mat u v)) →     ∃ ρ σ, IsNearTransversal L ρ σ

theorem OMA.solution : OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2.H1 := by
  sorry

