import Mathlib

namespace GcdFourier
open Finset

theorem gcd_sum_divisors {q : ℕ} (hq : 0 < q) :
    (∑ h ∈ range q, Nat.gcd (h+1) q) = ∑ d ∈ q.divisors, d * Nat.totient (q/d) := by
  have shift : (∑ h ∈ range q, q.gcd (h+1)) = ∑ h ∈ range q, q.gcd h := by
    apply add_right_cancel (b := q.gcd 0)
    rw [← sum_range_succ' (Nat.gcd q), sum_range_succ]
    simp
  have divides (h : ℕ) (_ : h ∈ range q) : q.gcd h ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q h, hq.ne'⟩
  calc
    _ = ∑ h ∈ range q, q.gcd (h+1) := sum_congr rfl fun h _ => Nat.gcd_comm _ _
    _ = ∑ h ∈ range q, q.gcd h := shift
    _ = ∑ d ∈ q.divisors, ∑ _h ∈ range q with q.gcd _h = d, d :=
      (sum_fiberwise_of_maps_to' divides (fun d : ℕ => d)).symm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
      simp [Nat.mul_comm]

theorem gcd_sum_le_tau {q : ℕ} (hq : 0 < q) :
    (∑ h ∈ range q, Nat.gcd (h+1) q) ≤ q * q.divisors.card := by
  rw [gcd_sum_divisors hq]
  calc
    _ ≤ ∑ _d ∈ q.divisors, q := by
      apply sum_le_sum
      intro d hd
      exact (Nat.mul_le_mul_left d (Nat.totient_le _)).trans_eq
        (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
    _ = _ := by simp [Nat.mul_comm]

end GcdFourier
