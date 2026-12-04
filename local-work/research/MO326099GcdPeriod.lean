import Mathlib

namespace GcdFourier
open Finset

theorem gcd_row (q k : ℕ) :
    (∑ h ∈ Finset.range q, (Nat.gcd (k + (h+1)) q : ℂ)) =
      ∑ h ∈ Finset.range q, (Nat.gcd (h+1) q : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let f (h : ℕ) : ℂ := Nat.gcd (k + (h + 1)) q
    have ends : f q = f 0 := by
      simp [f, show k + (q + 1) = (k + 1) + q by omega]
    have shift : (∑ h ∈ Finset.range q, f (h + 1)) = ∑ h ∈ Finset.range q, f h := by
      apply add_right_cancel (b := f 0)
      rw [← Finset.sum_range_succ', Finset.sum_range_succ, ends]
    apply Eq.trans _ ih
    simpa only [f, Nat.succ_add, Nat.add_succ] using shift

theorem gcd_row_prime {q : ℕ} (hq : q.Prime) :
    (∑ h ∈ Finset.range q, (Nat.gcd (h+1) q : ℂ)) = 2*(q:ℂ)-1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  rw [Finset.sum_range_succ]
  have small : (∑ h ∈ Finset.range n, (Nat.gcd (h+1) (n+1) : ℂ)) =
      ∑ _ ∈ Finset.range n, (1 : ℂ) := by
    apply Finset.sum_congr rfl
    intro h hh
    have hlt := Finset.mem_range.mp hh
    have hcop := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos h)
      (show h + 1 < n + 1 by omega))).symm
    simp [hcop.gcd_eq_one]
  rw [small]
  simp
  ring

theorem gcd_row_le (q : ℕ) :
    (∑ h ∈ Finset.range q, Nat.gcd (h+1) q) ≤ q * (q+1) / 2 := by
  calc
    _ ≤ ∑ h ∈ Finset.range q, (h+1) := Finset.sum_le_sum fun h _ =>
      Nat.gcd_le_left q (Nat.succ_pos h)
    _ = _ := by
      have hs := (Finset.sum_range_succ' (fun h : ℕ => h) q).symm
      simpa [Finset.sum_range_id, Nat.mul_comm] using hs

end GcdFourier
