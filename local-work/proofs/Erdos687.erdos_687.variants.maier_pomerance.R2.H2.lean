import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2

-- Step Erdos687.erdos_687.variants.maier_pomerance.R2.H2: hypothesis H2 of reduction Erdos687.erdos_687.variants.maier_pomerance.R2
-- Credit: @saphitv
-- H2 := ∀ ε : ℝ, 0 < ε →     ∀ᶠ x : ℕ in atTop, ∀ a : ℕ → ℕ,       let y := ⌊(x : ℝ) * Real.log x ^ (2 + ε)⌋₊ + 1       let z := min x y.sqrt       let survivors := (Icc 1 y).filter fun m =>         ∀ p ≤ z, p.Prime → ¬ (m ≡ a p [MOD p])       let primes := (Ioc z x).filter Nat.Prime       ∀ (U : Finset ℕ) (f : ℕ → ℕ), U.Nonempty → U ⊆ survivors → U.image f ⊆ primes →         (∀ m ∈ U, ∃ n ∈ U, n ≠ m ∧ f n = f m) →         (∀ m ∈ U, ∀ n ∈ U, f m = f n → m ≡ n [MOD f m]) →         U.card + (primes \ U.image f).card < survivors.card

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2.H2 := by
  sorry

