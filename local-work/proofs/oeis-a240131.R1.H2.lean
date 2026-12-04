import OMAReductions.R_oeis_a240131_R1

-- Step oeis-a240131.R1.H2: hypothesis H2 of reduction oeis-a240131.R1
-- Credit: @saphitv
-- H2 := ∀ b t : ℕ, 0 < b → (1+b^2).Prime → (2*t+1).Prime →     let p := ((⟨1,b⟩ : GaussianInt)^(2*t+1)).re.natAbs     p.Prime → (2*t+1)*b^2 ≤ p+1 →       ∃ a k s : ℕ, 0 < k ∧ (a^2+k^2).Prime ∧ p+2 < a^2+k^2 ∧         (s = 0 ∨ (2*s+1).Prime) ∧ ((⟨a,k⟩ : GaussianInt)^(2*s+1)).re.natAbs = p

theorem OMA.solution : OMA.R_oeis_a240131_R1.H2 := by
  sorry

