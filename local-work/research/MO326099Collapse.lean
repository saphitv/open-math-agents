import Mathlib

namespace GcdFourier
open Finset

axiom character_sum (q h : ℕ) (hq : 0 < q) (hh : h ∈ Finset.Icc 1 q) :
    (∑ d ∈ Finset.Icc 1 q,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * (h : ℂ) / (q : ℂ)))) =
      if h = q then (q : ℂ) else 0

theorem complete_sum (q : ℕ) (hq : 0 < q) (w : ℕ → ℕ → ℂ) :
    (∑ d ∈ Finset.Icc 1 q, ∑ d' ∈ Finset.Icc 1 q, ∑ h ∈ Finset.Icc 1 q,
      ∑ h' ∈ Finset.Icc 1 q, w h h' * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((d : ℂ) * (h : ℂ) + (d' : ℂ) * (h' : ℂ)) / (q : ℂ)))) =
      w q q * (q : ℂ) ^ 2 := by
  let s := Finset.Icc 1 q
  let E (d h : ℕ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((d : ℂ) * (h : ℂ) / (q : ℂ)))
  have hqs : q ∈ s := Finset.mem_Icc.mpr ⟨hq, le_rfl⟩
  have collapse (f : ℕ → ℂ) :
      (∑ d ∈ s, ∑ h ∈ s, f h * E d h) = f q * (q : ℂ) := by
    calc
      _ = ∑ h ∈ s, f h * (∑ d ∈ s, E d h) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = ∑ h ∈ s, (if h = q then f q * (q : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [show (∑ d ∈ s, E d h) = if h = q then (q : ℂ) else 0 from
          character_sum q h hq hh]
        split_ifs with heq
        · rw [heq]
        · exact mul_zero _
      _ = _ := by simp [hqs]
  have split_exp (d d' h h' : ℕ) :
      w h h' * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((d : ℂ) * (h : ℂ) + (d' : ℂ) * (h' : ℂ)) / (q : ℂ))) =
        (w h h' * E d h) * E d' h' := by
    simp only [E, add_div, mul_add, Complex.exp_add, mul_assoc]
  simp_rw [split_exp]
  calc
    _ = ∑ d ∈ s, ∑ h ∈ s, ∑ d' ∈ s, ∑ h' ∈ s, (w h h' * E d h) * E d' h' := by
      apply Finset.sum_congr rfl
      intro d hd
      exact Finset.sum_comm
    _ = ∑ d ∈ s, ∑ h ∈ s, (w h q * (q : ℂ)) * E d h := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro h hh
      rw [collapse (fun h' => w h h' * E d h)]
      ring
    _ = _ := by
      rw [collapse (fun h => w h q * (q : ℂ))]
      ring

end GcdFourier
