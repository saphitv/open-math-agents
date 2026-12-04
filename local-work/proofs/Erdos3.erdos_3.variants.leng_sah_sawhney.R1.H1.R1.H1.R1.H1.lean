import OMAReductions.R_Erdos3_erdos_3_variants_leng_sah_sawhney_R1_H1_R1_H1_R1

-- Step Erdos3.erdos_3.variants.leng_sah_sawhney.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos3.erdos_3.variants.leng_sah_sawhney.R1.H1.R1.H1.R1
-- Credit: @saphitv
-- H1 := ∀ k : ℕ, 5 ≤ k → ∀ θ β : ℝ, 0 < θ → 0 < β →   ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,     ∀ (N : ℕ) (A : Finset ℕ), 3 ≤ N → 0 < A.card → A ⊆ Icc 1 N →       let S := Icc 1 N       let δ := (A.card : ℝ) / N       let loss := C * (1 + Real.log ((N : ℝ) / A.card)) ^ D       let f (x : ℕ) : ℝ := if x ∈ A then 1 else 0       let L := 2^k * N + 1       let r := k-1       let ap (p : ℕ × ℕ × ℕ) := (range p.2.2).image (fun i => p.1 + i*p.2.1)       Real.exp (Real.exp loss) < (N : ℝ) →       ∃ (g : ℕ → ℝ) (P : Finset (ℕ × ℕ × ℕ)),         (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x ∉ S, g x = 0) ∧         (∀ V : Set ℝ, ∑ x ∈ S.filter (fun x => g x ∈ V), f x =           ∑ x ∈ S.filter (fun x => g x ∈ V), g x) ∧         (P : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint ap ∧ P.biUnion ap ⊆ S ∧         ((S \ P.biUnion ap).card : ℝ) ≤ β * δ^(k+1) * N ∧         (∀ p ∈ P, 0 < p.2.1 ∧ (N : ℝ)^Real.exp (-loss) ≤ (p.2.2 : ℝ) ∧           ∀ x ∈ ap p, ∀ y ∈ ap p, g x = g y) ∧         (∑ x : ZMod L, ∑ t : Fin r → ZMod L, ∏ ω : Fin r → Bool,           (f - g) (x + ∑ i : Fin r, if ω i then t i else 0).val) / ((L : ℝ)^k)           ≤ θ * δ^(k * 2^r)

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_leng_sah_sawhney_R1_H1_R1_H1_R1.H1 := by
  sorry

