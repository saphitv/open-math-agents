import Mathlib
namespace GcdFourier
open Finset

theorem boundary_weights (n : ℕ) (w : ℕ → ℕ → ℂ) :
    (∑ h ∈ range (n + 1), ∑ j ∈ range (n + 1), w h j *
      ((if h = n then (n + 1 : ℂ) else 0) - 1) *
      ((if j = n then (n + 1 : ℂ) else 0) - 1)) =
      (n + 1 : ℂ)^2 * w n n - (n + 1 : ℂ) * (∑ j ∈ range (n + 1), w n j)
      - (n + 1 : ℂ) * (∑ h ∈ range (n + 1), w h n)
      + ∑ h ∈ range (n + 1), ∑ j ∈ range (n + 1), w h j := by
  let Q : ℂ := n + 1
  let K (i : ℕ) : ℂ := (if i = n then Q else 0) - 1
  have contract (f : ℕ → ℂ) :
      (∑ i ∈ range (n + 1), f i * K i) = Q * f n - ∑ i ∈ range (n + 1), f i := by
    simp [K, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_comm]
  change (∑ h ∈ range (n + 1), ∑ j ∈ range (n + 1), w h j * K h * K j) = _
  calc
    _ = ∑ h ∈ range (n + 1),
          (Q * w h n - ∑ j ∈ range (n + 1), w h j) * K h := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [contract (fun j => w h j * K h), sub_mul, Finset.sum_mul]
      ring
    _ = Q * (Q * w n n - ∑ j ∈ range (n + 1), w n j)
          - ∑ h ∈ range (n + 1), (Q * w h n - ∑ j ∈ range (n + 1), w h j) :=
      contract _
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [Q]
      ring

end GcdFourier
