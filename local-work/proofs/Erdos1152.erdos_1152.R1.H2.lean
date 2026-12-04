import OMAReductions.R_Erdos1152_erdos_1152_R1

-- Step Erdos1152.erdos_1152.R1.H2: hypothesis H2 of reduction Erdos1152.erdos_1152.R1
-- Credit: @saphitv
-- H2 := ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →     (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →     ∀ d : ℕ → ℕ, Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 1) →       ∃ f : ℝ → ℝ, Continuous f ∧         ∀ p : ℕ → ℝ[X],           (∀ n : ℕ, 1 ≤ n → (p n).natDegree ≤ d n) →           (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →             ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),               ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t))

theorem OMA.solution : OMA.R_Erdos1152_erdos_1152_R1.H2 := by
  sorry

