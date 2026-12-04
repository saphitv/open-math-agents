import Mathlib
import Mathlib.Data.Nat.Factorization.Basic

open scoped BigOperators

namespace Erdos1108PrimePower

private theorem factorization_add_eq_of_extra_dvd {a b q : ℕ}
    (hq : q.Prime) (ha : a ≠ 0) (hb : q ^ (a.factorization q + 1) ∣ b) :
    (a + b).factorization q = a.factorization q := by
  have hab : a + b ≠ 0 := by omega
  have h₀ : q ^ a.factorization q ∣ a :=
    (hq.pow_dvd_iff_le_factorization ha).2 le_rfl
  have h₁ : q ^ a.factorization q ∣ b :=
    (pow_dvd_pow q (Nat.le_succ _)).trans hb
  have hlo := (hq.pow_dvd_iff_le_factorization hab).1 (dvd_add h₀ h₁)
  have hhi : ¬ a.factorization q + 1 ≤ (a + b).factorization q := by
    intro h
    have hd := (hq.pow_dvd_iff_le_factorization hab).2 h
    exact (Nat.pow_succ_factorization_not_dvd ha hq) ((Nat.dvd_add_iff_left hb).2 hd)
  omega

/-- A gap after an index `n` can force the prime valuation of the entire sum to equal
that of `n!`. This happens when the gap contains a multiple of `q` before the next
factorial index. -/
theorem factorization_sum_eq_of_gap {S : Finset ℕ} {n j q : ℕ}
    (hn : n ∈ S) (hq : q.Prime) (hnj : n ≤ j) (hqj : q ∣ j + 1)
    (hgap : ∀ i ∈ S.erase n, j < i) :
    (∑ i ∈ S, i.factorial).factorization q = n.factorial.factorization q := by
  have hpow : q ^ (n.factorial.factorization q + 1) ∣ (j + 1).factorial := by
    rw [pow_succ', Nat.factorial_succ]
    refine mul_dvd_mul hqj (Dvd.dvd.trans ?_ (Nat.factorial_dvd_factorial hnj))
    exact (hq.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).2 le_rfl
  have htail : q ^ (n.factorial.factorization q + 1) ∣
      ∑ i ∈ S.erase n, i.factorial := by
    apply Finset.dvd_sum
    intro i hi
    exact hpow.trans (Nat.factorial_dvd_factorial (hgap i hi))
  have hsum : (∑ i ∈ S, i.factorial) = n.factorial + ∑ i ∈ S.erase n, i.factorial := by
    conv_lhs => rw [← Finset.insert_erase hn, Finset.sum_insert (Finset.notMem_erase n S)]
  rw [hsum]
  exact factorization_add_eq_of_extra_dvd hq (Nat.factorial_ne_zero n) htail

/-- Under the gap condition, a perfect power's exponent must divide the corresponding
prime valuation of the least factorial. -/
theorem exponent_dvd_factorial_factorization_of_gap {S : Finset ℕ} {n j q m k : ℕ}
    (hn : n ∈ S) (hq : q.Prime) (hnj : n ≤ j) (hqj : q ∣ j + 1)
    (hgap : ∀ i ∈ S.erase n, j < i) (hpow : m ^ k = ∑ i ∈ S, i.factorial) :
    k ∣ n.factorial.factorization q := by
  have hv := factorization_sum_eq_of_gap hn hq hnj hqj hgap
  rw [← hpow, Nat.factorization_pow] at hv
  exact ⟨m.factorization q, hv.symm⟩

/-- An odd least index needs no extra gap to force the 2-adic valuation. -/
theorem exponent_dvd_two_factorization_of_odd_min {S : Finset ℕ} {n m k : ℕ}
    (hn : n ∈ S) (hmin : ∀ i ∈ S, n ≤ i) (hodd : Odd n)
    (hpow : m ^ k = ∑ i ∈ S, i.factorial) :
    k ∣ n.factorial.factorization 2 := by
  have htwo : 2 ∣ n + 1 := by
    obtain ⟨a, ha⟩ := hodd
    exact ⟨a + 1, by omega⟩
  apply exponent_dvd_factorial_factorization_of_gap hn Nat.prime_two le_rfl htwo _ hpow
  intro i hi
  exact lt_of_le_of_ne (hmin i (Finset.mem_erase.mp hi).2)
    (Finset.mem_erase.mp hi).1.symm

end Erdos1108PrimePower

#print axioms Erdos1108PrimePower.exponent_dvd_two_factorization_of_odd_min
