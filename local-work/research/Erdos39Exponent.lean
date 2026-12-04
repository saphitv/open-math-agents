import Mathlib

/-! Downward closure of the integer density exponent in the Sidon reduction. -/

namespace OMA.SidonDensity

theorem bound_of_larger_index {N C A k l : ℕ} (hN : 1 ≤ N)
    (hk : 2 < k) (hkl : k ≤ l)
    (h : N ^ (l - 2) ≤ C ^ (2 * l) * A ^ (2 * l)) :
    N ^ (k - 2) ≤ C ^ (2 * k) * A ^ (2 * k) := by
  rw [← mul_pow] at h ⊢
  have hl : 2 ≤ l := by omega
  have hk' : 2 ≤ k := by omega
  have hexp : (k - 2) * l ≤ (l - 2) * k := by
    have ht := Nat.sub_add_cancel hk'
    have hu := Nat.sub_add_cancel hl
    nlinarith
  have hpow : (N ^ (k - 2)) ^ l ≤ ((C * A) ^ (2 * k)) ^ l := by
    calc
      (N ^ (k - 2)) ^ l = N ^ ((k - 2) * l) := by rw [pow_mul]
      _ ≤ N ^ ((l - 2) * k) := Nat.pow_le_pow_right hN hexp
      _ = (N ^ (l - 2)) ^ k := by rw [pow_mul]
      _ ≤ ((C * A) ^ (2 * l)) ^ k := Nat.pow_le_pow_left h k
      _ = ((C * A) ^ (2 * k)) ^ l := by simp only [← pow_mul, Nat.mul_assoc, Nat.mul_comm l k]
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by omega : l ≠ 0)).mp hpow

theorem eventual_bound_of_cofinal {A : Set ℕ}
    (h : ∀ k : ℕ, ∃ l C N₀ : ℕ, k ≤ l ∧ ∀ N : ℕ, N₀ ≤ N →
      N ^ (l - 2) ≤ C ^ (2 * l) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * l)) :
    ∀ k : ℕ, 2 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      N ^ (k - 2) ≤ C ^ (2 * k) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * k) := by
  intro k hk
  obtain ⟨l, C, N₀, hkl, hl⟩ := h k
  refine ⟨C, max 1 N₀, fun N hN => ?_⟩
  exact bound_of_larger_index ((le_max_left _ _).trans hN) hk hkl
    (hl N ((le_max_right _ _).trans hN))

end OMA.SidonDensity

#print axioms OMA.SidonDensity.eventual_bound_of_cofinal
