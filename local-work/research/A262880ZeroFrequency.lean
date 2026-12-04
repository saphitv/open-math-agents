import FormalConjecturesForMathlib.NumberTheory.PolygonalNumber
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

-- The Fourier definitions below are copied from the merged R3 reduction by @perturbedmuffin.

/-!
Complete the triangular square to test solubility at prime powers. For the
global count, restrict each summand to at most n and use modulus 4*n+1,
so a congruent sum is an exact sum. The expected order of the count is
sqrt(n), from one square-root range and three cube-root ranges divided
by the length of the interval. The Fourier sums here are unnormalized,
so the anticipated major contribution includes the modulus.
-/

namespace OMA.R_OeisA262880_conjecture_1_R3

open Finset AddChar

private def indices (n : ℕ) (f : ℕ → ℕ) (start : ℕ) : Finset ℕ :=
  (Icc start n).filter fun x => f x ≤ n

private noncomputable def exponentialSum (n : ℕ) (f : ℕ → ℕ) (start : ℕ)
    (j : ZMod (4 * n + 1)) : ℂ :=
  ∑ x ∈ indices n f start, ZMod.stdAddChar ((f x : ZMod (4 * n + 1)) * j)

private noncomputable def coefficient (bc : ℕ × ℕ) (n : ℕ) (j : ZMod (4 * n + 1)) : ℂ :=
  exponentialSum n Nat.triangular 1 j *
  exponentialSum n (fun x => x ^ 3) 0 j *
  exponentialSum n (fun y => bc.1 * y ^ 3) 0 j *
  exponentialSum n (fun z => bc.2 * z ^ 3) 0 j *
  ZMod.stdAddChar (-((n : ZMod (4 * n + 1)) * j))

private noncomputable def major (n : ℕ) : Finset (ZMod (4 * n + 1)) := by
  classical
  exact univ.filter fun j =>
    ∃ q ∈ Icc 1 (Nat.log 2 n), ∃ a ∈ range (q + 1),
      Int.natAbs (((j.val * q : ℕ) : ℤ) - ((a * (4 * n + 1) : ℕ) : ℤ)) * n ≤
        Nat.log 2 n * (4 * n + 1)

private noncomputable def majorContribution (bc : ℕ × ℕ) (n : ℕ) : ℝ :=
  (∑ j ∈ major n, coefficient bc n j).re

private noncomputable def minorContribution (bc : ℕ × ℕ) (n : ℕ) : ℝ :=
  (∑ j ∈ (major n)ᶜ, coefficient bc n j).re

private theorem zero_mem_major {n : ℕ} (hn : 2 ≤ n) :
    (0 : ZMod (4 * n + 1)) ∈ major n := by
  classical
  simp only [major, mem_filter, mem_univ, true_and]
  refine ⟨1, ?_, 0, by simp, ?_⟩
  · exact mem_Icc.mpr ⟨le_rfl, Nat.log_pos (by decide) hn⟩
  · simp

private theorem coefficient_zero_re (bc : ℕ × ℕ) (n : ℕ) :
    (coefficient bc n 0).re =
      ((indices n Nat.triangular 1).card : ℝ) *
      ((indices n (fun x => x ^ 3) 0).card : ℝ) *
      ((indices n (fun y => bc.1 * y ^ 3) 0).card : ℝ) *
      ((indices n (fun z => bc.2 * z ^ 3) 0).card : ℝ) := by
  simp [coefficient, exponentialSum, Complex.mul_re, Complex.mul_im]

private theorem card_triangular_ge {n r : ℕ} (hr : 1 ≤ r) (h : 34 * r ^ 6 ≤ n) :
    r ^ 3 ≤ (indices n Nat.triangular 1).card := by
  have hr3 : 1 ≤ r ^ 3 := Nat.one_le_pow 3 r hr
  have hrn : r ^ 3 ≤ n := by
    have hh : r ^ 3 ≤ (r ^ 3) * (r ^ 3) := by
      simpa using Nat.mul_le_mul_left (r ^ 3) hr3
    nlinarith
  have hsub : Icc 1 (r ^ 3) ⊆ indices n Nat.triangular 1 := by
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := mem_Icc.mp hw
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hw₁, hw₂.trans hrn⟩, ?_⟩
    have hm := Nat.mul_le_mul hw₂ (show w + 1 ≤ 2 * r ^ 3 by omega)
    rw [Nat.triangular]
    exact (Nat.div_le_self _ _).trans (by nlinarith)
  simpa using card_le_card hsub

private theorem card_cube_ge {a n r : ℕ} (hr : 1 ≤ r) (ha : a ≤ 34) (h : 34 * r ^ 6 ≤ n) :
    r ^ 2 ≤ (indices n (fun x => a * x ^ 3) 0).card := by
  have hr3 : 1 ≤ r ^ 3 := Nat.one_le_pow 3 r hr
  have hrn : r ^ 2 ≤ n := by
    have hpow := Nat.pow_le_pow_right hr (show 2 ≤ 6 by decide)
    omega
  have hsub : Icc 0 (r ^ 2) ⊆ indices n (fun x => a * x ^ 3) 0 := by
    intro x hx
    have hx₂ := (mem_Icc.mp hx).2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hx₂.trans hrn⟩, ?_⟩
    have hp := Nat.pow_le_pow_left hx₂ 3
    rw [← pow_mul] at hp
    exact (Nat.mul_le_mul ha hp).trans h
  have hc := card_le_card hsub
  simp only [Nat.card_Icc, Nat.sub_zero] at hc
  omega

private theorem zero_re_ge {bc : ℕ × ℕ} {n r : ℕ}
    (hr : 1 ≤ r) (hb : bc.1 ≤ 34) (hc : bc.2 ≤ 34) (h : 34 * r ^ 6 ≤ n) :
    (r : ℝ) ^ 9 ≤ (coefficient bc n 0).re := by
  rw [coefficient_zero_re]
  have h₁ : (r : ℝ) ^ 3 ≤ (indices n Nat.triangular 1).card := by
    exact_mod_cast card_triangular_ge hr h
  have h₂ : (r : ℝ) ^ 2 ≤ (indices n (fun x => x ^ 3) 0).card := by
    exact_mod_cast (show r ^ 2 ≤ (indices n (fun x => x ^ 3) 0).card by
      simpa only [one_mul] using card_cube_ge hr (a := 1) (by decide) h)
  have h₃ : (r : ℝ) ^ 2 ≤ (indices n (fun x => bc.1 * x ^ 3) 0).card := by
    exact_mod_cast card_cube_ge hr hb h
  have h₄ : (r : ℝ) ^ 2 ≤ (indices n (fun x => bc.2 * x ^ 3) 0).card := by
    exact_mod_cast card_cube_ge hr hc h
  calc
    _ = (r : ℝ) ^ 3 * (r : ℝ) ^ 2 * (r : ℝ) ^ 2 * (r : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- The zero frequency alone already has the scale demanded by H2. -/
theorem zero_frequency_scale {bc : ℕ × ℕ} {n : ℕ}
    (hb : bc.1 ≤ 34) (hc : bc.2 ≤ 34) (hn : 60 < n) :
    (4 * (n : ℝ) + 1) * Real.sqrt n ≤ 511360 * (coefficient bc n 0).re := by
  let P := fun r : ℕ => 34 * r ^ 6 ≤ n
  let r := Nat.findGreatest P (n + 1)
  have h1 : P 1 := by dsimp [P]; omega
  have hr : 1 ≤ r := Nat.le_findGreatest (by omega) h1
  have hfit : 34 * r ^ 6 ≤ n := Nat.findGreatest_spec (by omega) h1
  have hr_le : r ≤ n := by
    have := Nat.pow_le_pow_right hr (show 1 ≤ 6 by decide)
    simp only [pow_one] at this
    omega
  have hnext : n < 34 * (r + 1) ^ 6 := by
    have hnfit : ¬ P (r + 1) :=
      Nat.findGreatest_is_greatest (P := P) (by change r < r + 1; omega) (by omega)
    exact lt_of_not_ge hnfit
  have hsmall : n ≤ 2176 * r ^ 6 := by
    have hp := Nat.pow_le_pow_left (show r + 1 ≤ 2 * r by omega) 6
    rw [mul_pow] at hp
    norm_num at hp
    nlinarith
  have hN : (n : ℝ) ≤ 2176 * (r : ℝ) ^ 6 := by exact_mod_cast hsmall
  have hR : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hS : Real.sqrt (n : ℝ) ≤ 47 * (r : ℝ) ^ 3 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [pow_nonneg hR 6]
  have h5 : 4 * (n : ℝ) + 1 ≤ 5 * n := by
    exact_mod_cast (show 4 * n + 1 ≤ 5 * n by omega)
  calc
    _ ≤ (5 * (2176 * (r : ℝ) ^ 6)) * (47 * (r : ℝ) ^ 3) := by
      apply mul_le_mul _ hS (Real.sqrt_nonneg _) (by positivity)
      linarith
    _ = 511360 * (r : ℝ) ^ 9 := by ring
    _ ≤ _ := by gcongr; exact zero_re_ge hr hb hc hfit

/-- Retaining a fixed positive fraction of the zero term suffices for H2. -/
theorem major_scale_of_retained_zero (bc : ℕ × ℕ) (n : ℕ) (K : ℝ)
    (hb : bc.1 ≤ 34) (hc : bc.2 ≤ 34) (hn : 60 < n)
    (h : (coefficient bc n 0).re ≤ K * majorContribution bc n) :
    (4 * (n : ℝ) + 1) * Real.sqrt n ≤ (511360 * K) * majorContribution bc n := by
  calc
    _ ≤ 511360 * (coefficient bc n 0).re := zero_frequency_scale hb hc hn
    _ ≤ 511360 * (K * majorContribution bc n) := by gcongr
    _ = _ := by ring

/-- An explicit lower bound on cancellation among the nonzero major frequencies suffices for H2. -/
theorem major_scale_of_tail (bc : ℕ × ℕ) (n : ℕ) (ρ : ℝ)
    (hb : bc.1 ≤ 34) (hc : bc.2 ≤ 34) (hn : 60 < n) (hρ : 0 ≤ ρ)
    (htail : -(1 - ρ) * (coefficient bc n 0).re ≤
        (∑ j ∈ (major n).erase 0, coefficient bc n j).re) :
    ρ * ((4 * (n : ℝ) + 1) * Real.sqrt n) ≤ 511360 * majorContribution bc n := by
  have hsum : majorContribution bc n =
      (∑ j ∈ (major n).erase 0, coefficient bc n j).re + (coefficient bc n 0).re := by
    unfold majorContribution
    rw [← sum_erase_add (major n) (coefficient bc n) (zero_mem_major (by omega)), Complex.add_re]
  have hmajor : ρ * (coefficient bc n 0).re ≤ majorContribution bc n := by
    rw [hsum]
    nlinarith
  calc
    _ ≤ ρ * (511360 * (coefficient bc n 0).re) :=
      mul_le_mul_of_nonneg_left (zero_frequency_scale hb hc hn) hρ
    _ = 511360 * (ρ * (coefficient bc n 0).re) := by ring
    _ ≤ _ := by gcongr

#print axioms major_scale_of_tail
#print axioms zero_frequency_scale
#print axioms major_scale_of_retained_zero

end OMA.R_OeisA262880_conjecture_1_R3
