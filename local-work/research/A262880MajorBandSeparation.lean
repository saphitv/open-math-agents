import Mathlib.Data.Int.NatAbs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.A262880MajorBandSeparation

/-- Above the quadratic cutoff, two bands containing the same Fourier
frequency must have the same rational center. This permits grouping by
reduced denominator without overlapping distinct centers. -/
theorem same_center_of_overlap {n j q a r b : ℕ}
    (hq : q ≤ Nat.log 2 n) (hr : r ≤ Nat.log 2 n)
    (hn : 2 * (Nat.log 2 n) ^ 2 < n)
    (h₁ : Int.natAbs ((j * q : ℕ) - (a * (4 * n + 1) : ℕ) : ℤ) * n ≤
      Nat.log 2 n * (4 * n + 1))
    (h₂ : Int.natAbs ((j * r : ℕ) - (b * (4 * n + 1) : ℕ) : ℤ) * n ≤
      Nat.log 2 n * (4 * n + 1)) :
    a * r = b * q := by
  let L : ℕ := Nat.log 2 n
  let M : ℕ := 4 * n + 1
  let x : ℤ := (j : ℤ) * q - (a : ℤ) * M
  let y : ℤ := (j : ℤ) * r - (b : ℤ) * M
  let d : ℤ := (a : ℤ) * r - (b : ℤ) * q
  have hM : 0 < (M : ℤ) := by dsimp [M]; omega
  have h₁' : |x| * (n : ℤ) ≤ (L : ℤ) * M := by
    simpa only [x, M, L, Nat.cast_mul, Int.natCast_natAbs, Nat.cast_add, Nat.cast_ofNat] using
      (show ((Int.natAbs ((j*q : ℕ) - (a*M : ℕ) : ℤ) * n : ℕ) : ℤ) ≤
        ((L * M : ℕ) : ℤ) by exact_mod_cast h₁)
  have h₂' : |y| * (n : ℤ) ≤ (L : ℤ) * M := by
    simpa only [y, M, L, Nat.cast_mul, Int.natCast_natAbs, Nat.cast_add, Nat.cast_ofNat] using
      (show ((Int.natAbs ((j*r : ℕ) - (b*M : ℕ) : ℤ) * n : ℕ) : ℤ) ≤
        ((L * M : ℕ) : ℤ) by exact_mod_cast h₂)
  have hd : d * (M : ℤ) = (q : ℤ) * y - (r : ℤ) * x := by
    dsimp [d, x, y]
    ring
  have hbound : |d| * (n : ℤ) ≤ (L : ℤ) * ((r : ℤ) + q) := by
    apply (mul_le_mul_iff_right₀ hM).mp
    calc
      _ = |d * (M : ℤ)| * (n : ℤ) := by rw [abs_mul, abs_of_pos hM]; ring
      _ ≤ (|(q : ℤ) * y| + |(r : ℤ) * x|) * (n : ℤ) := by
        rw [hd]
        exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Int.natCast_nonneg _)
      _ = (q : ℤ) * (|y| * n) + (r : ℤ) * (|x| * n) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg q), abs_of_nonneg (Int.natCast_nonneg r)]
        ring
      _ ≤ (q : ℤ) * ((L : ℤ) * M) + (r : ℤ) * ((L : ℤ) * M) :=
        add_le_add (mul_le_mul_of_nonneg_left h₂' (Int.natCast_nonneg _))
          (mul_le_mul_of_nonneg_left h₁' (Int.natCast_nonneg _))
      _ = _ := by ring
  have hqr : (L : ℤ) * ((r : ℤ) + q) ≤ 2 * (L : ℤ) ^ 2 := by
    have hq' : (q : ℤ) ≤ L := by exact_mod_cast hq
    have hr' : (r : ℤ) ≤ L := by exact_mod_cast hr
    calc
      _ ≤ (L : ℤ) * ((L : ℤ) + L) :=
        mul_le_mul_of_nonneg_left (add_le_add hr' hq') (Int.natCast_nonneg _)
      _ = _ := by ring
  have hlarge : 2 * (L : ℤ) ^ 2 < n := by exact_mod_cast hn
  have hd₀ : d = 0 := by
    by_contra hnot
    have habs : 1 ≤ |d| := by
      have := abs_pos.mpr hnot
      omega
    have hmul : (n : ℤ) ≤ |d| * n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right habs (Int.natCast_nonneg n)
    exact (not_le_of_gt hlarge) ((hmul.trans hbound).trans hqr)
  have hh : (a : ℤ) * r = (b : ℤ) * q := sub_eq_zero.mp hd₀
  exact_mod_cast hh

private theorem two_mul_sq_lt_two_pow (k : ℕ) (hk : 7 ≤ k) :
    2 * k ^ 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 from pow_succ _ _]
    have hk₂ : 4 * k ≤ k ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right k (show 4 ≤ k by omega)
    nlinarith

/-- The separation criterion holds throughout the infinite range from 73. -/
theorem separation_cutoff {n : ℕ} (hn : 73 ≤ n) : 2 * (Nat.log 2 n) ^ 2 < n := by
  by_cases h : n < 128
  · have hl : Nat.log 2 n < 7 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).2 (by exact h)
    have hp := Nat.pow_le_pow_left (show Nat.log 2 n ≤ 6 by omega) 2
    norm_num at hp
    omega
  · have hl : 7 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by exact Nat.le_of_not_gt h)
    exact (two_mul_sq_lt_two_pow _ hl).trans_le (Nat.pow_log_le_self _ (by omega))

/-- A band with a nonreduced rational center is contained in the band at its reduced center. -/
theorem exists_reduced_center {n j q a : ℕ} (hq : 0 < q) (ha : a ≤ q) (hql : q ≤ Nat.log 2 n)
    (h : Int.natAbs ((j * q : ℕ) - (a * (4 * n + 1) : ℕ) : ℤ) * n ≤
      Nat.log 2 n * (4 * n + 1)) :
    ∃ q' a' : ℕ, 0 < q' ∧ a' ≤ q' ∧ q' ≤ Nat.log 2 n ∧ a'.Coprime q' ∧
      Int.natAbs ((j * q' : ℕ) - (a' * (4 * n + 1) : ℕ) : ℤ) * n ≤
        Nat.log 2 n * (4 * n + 1) := by
  let d := a.gcd q
  let q' := q / d
  let a' := a / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right a hq
  have hqd : q' * d = q := Nat.div_mul_cancel (Nat.gcd_dvd_right a q)
  have had : a' * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a q)
  have hscaled :
      Int.natAbs ((j * q : ℕ) - (a * (4 * n + 1) : ℕ) : ℤ) =
        Int.natAbs ((j * q' : ℕ) - (a' * (4 * n + 1) : ℕ) : ℤ) * d := by
    rw [← Int.natAbs_natCast d, ← Int.natAbs_mul]
    congr 1
    push_cast
    have hqz : (q' : ℤ) * d = q := by exact_mod_cast hqd
    have haz : (a' : ℤ) * d = a := by exact_mod_cast had
    rw [← hqz, ← haz]
    ring
  refine ⟨q', a', Nat.div_gcd_pos_of_pos_right a hq, Nat.div_le_div_right ha,
    (Nat.div_le_self _ _).trans hql, Nat.coprime_div_gcd_div_gcd hd, ?_⟩
  rw [hscaled] at h
  apply le_trans _ h
  apply Nat.mul_le_mul_right
  have hfactor (x : ℕ) : x ≤ x * d := by
    simpa only [mul_one] using Nat.mul_le_mul_left x (show 1 ≤ d from hd)
  exact hfactor _

/-- Reduced positive-denominator centers of the same band are unique at and above the cutoff. -/
theorem reduced_center_unique {n j q a r b : ℕ} (hn : 73 ≤ n)
    (hr₀ : 0 < r) (hq : q ≤ Nat.log 2 n) (hr : r ≤ Nat.log 2 n)
    (ha : a.Coprime q) (hb : b.Coprime r)
    (h₁ : Int.natAbs ((j * q : ℕ) - (a * (4 * n + 1) : ℕ) : ℤ) * n ≤
      Nat.log 2 n * (4 * n + 1))
    (h₂ : Int.natAbs ((j * r : ℕ) - (b * (4 * n + 1) : ℕ) : ℤ) * n ≤
      Nat.log 2 n * (4 * n + 1)) :
    q = r ∧ a = b := by
  have he := same_center_of_overlap hq hr (separation_cutoff hn) h₁ h₂
  have hqr : q ∣ r := ha.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_left q b)
  have hrq : r ∣ q := hb.symm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left r a)
  have hqr' := Nat.dvd_antisymm hqr hrq
  refine ⟨hqr', Nat.eq_of_mul_eq_mul_right hr₀ ?_⟩
  simpa only [hqr'] using he

#print axioms reduced_center_unique
#print axioms exists_reduced_center
#print axioms separation_cutoff
#print axioms same_center_of_overlap

end OMA.A262880MajorBandSeparation
