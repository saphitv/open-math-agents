import Mathlib

namespace RegularityDensityIncrement

open Finset

/-- A low-density block forces a denser block of nonnegligible mass. The condition on
the two budgets accounts separately for the small blocks and for the small increments. -/
theorem extract_block {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w v : ι → ℝ) (d ε δ γ : ℝ) {j : ι} (hj : j ∈ s)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, v i ≤ 1) (hd : 0 ≤ d)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hmass : ∑ i ∈ s, w i = 1)
    (haverage : ∑ i ∈ s, w i * v i = d)
    (hbad : v j ≤ d - ε)
    (hbudget : γ + (s.card : ℝ) * δ < w j * ε) :
    ∃ i ∈ s, i ≠ j ∧ δ ≤ w i ∧ d + γ < v i := by
  classical
  by_contra! hno
  have hsmall (i : ι) (hi : i ∈ s.erase j) : w i * (v i - d) ≤ w i * γ + δ := by
    have hs := Finset.mem_erase.mp hi
    by_cases hi' : δ ≤ w i
    · have h := hno i hs.2 hs.1 hi'
      have hm := mul_le_mul_of_nonneg_left (show v i - d ≤ γ by linarith) (hw i hs.2)
      linarith
    · have hdiff : v i - d ≤ 1 := by linarith [hv i hs.2]
      have hp := mul_le_mul_of_nonneg_left hdiff (hw i hs.2)
      have hγw := mul_nonneg (hw i hs.2) hγ
      linarith
  have hzero : ∑ i ∈ s, w i * (v i - d) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, haverage, hmass, one_mul, sub_self]
  have hbal : (∑ i ∈ s.erase j, w i * (v i - d)) + w j * (v j - d) = 0 :=
    (Finset.sum_erase_add _ _ hj).trans hzero
  have hdefect := mul_le_mul_of_nonneg_left (show v j - d ≤ -ε by linarith) (hw j hj)
  have hcompMass : ∑ i ∈ s.erase j, w i ≤ 1 := by
    rw [← hmass]
    exact Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i hi _ => hw i hi)
  have hbound := Finset.sum_le_sum hsmall
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hbound
  have hmγ := mul_le_mul_of_nonneg_right hcompMass hγ
  have hcard : ((s.erase j).card : ℝ) ≤ s.card := by
    exact_mod_cast Finset.card_le_card (erase_subset j s)
  have hmδ := mul_le_mul_of_nonneg_right hcard hδ
  linarith

/-- A uniform positive increment bounds the number of steps while densities stay below one. -/
theorem iteration_bound (d : ℕ → ℝ) (δ : ℝ) (n : ℕ)
    (hstep : ∀ i < n, δ ≤ d (i + 1) - d i) (hcap : d n ≤ 1) :
    d 0 + n * δ ≤ 1 := by
  suffices h : d 0 + n * δ ≤ d n by exact h.trans hcap
  clear hcap
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (fun i hi => hstep i (by omega))
    have h₂ := hstep n (by omega)
    push_cast
    linarith

/-- A positive continuous tolerance on the closed density interval gives a uniform
increment, so an iteration with this increment cannot continue forever. -/
theorem continuous_increment_stops (d : ℕ → ℝ) (ε : ℝ → ℝ)
    (hd : ∀ i, d i ∈ Set.Icc 0 1)
    (hc : ContinuousOn ε (Set.Icc 0 1))
    (hp : ∀ t ∈ Set.Icc 0 1, 0 < ε t) :
    ∃ i, d (i + 1) - d i < ε (d i) := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by simp⟩ hc
  have hpos := hp t ht
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 - d 0) / ε t)
  have hb := iteration_bound d (ε t) n
    (fun i _ => (hmin (hd i)).trans (h i)) (hd n).2
  have hs := (div_lt_iff₀ hpos).mp hn
  linarith

#print axioms continuous_increment_stops
#print axioms extract_block
#print axioms iteration_bound

end RegularityDensityIncrement
