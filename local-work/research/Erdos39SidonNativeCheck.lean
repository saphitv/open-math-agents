import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic

open Filter

def Erdos39Claim : Prop :=
  ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
    ∀ᵉ  (ε  > (0 : ℝ)),
    (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop] fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)

namespace OMA.R_Erdos39_erdos_39_R3
def H2 : Prop :=
  ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧ ∀ k : ℕ, 2 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    N ^ (k - 2) ≤ C ^ (2 * k) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * k)

end OMA.R_Erdos39_erdos_39_R3


open Filter

namespace OMA.Erdos39SidonNative

private theorem integer_power_of_density {A : Set ℕ} {k N : ℕ} (hk : 2 < k)
    (h : (N : ℝ) ^ (1 / 2 - 1 / (k : ℝ)) ≤ (((Set.Icc 1 N) ∩ A).ncard : ℝ)) :
    N ^ (k - 2) ≤ ((Set.Icc 1 N) ∩ A).ncard ^ (2 * k) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg N) _) h (2 * k)
  rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg N)] at hpow
  have hexp : (1 / 2 - 1 / (k : ℝ)) * ((2 * k : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (show 2 ≤ k by omega)]
    field_simp [hk0]
  rw [hexp, Real.rpow_natCast] at hpow
  exact_mod_cast hpow

/-- A strictly stronger real lower-bound exponent absorbs its multiplicative constant. -/
theorem integer_bound_of_stronger_bigO {A : Set ℕ} {k : ℕ} {α : ℝ} (hk : 2 < k)
    (hα : 1 / 2 - 1 / (k : ℝ) < α)
    (h : (fun N : ℕ => (N : ℝ) ^ α) =O[atTop] fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, N ^ (k - 2) ≤ ((Set.Icc 1 N) ∩ A).ncard ^ (2 * k) := by
  obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.mp h
  let p : ℝ := 1 / 2 - 1 / (k : ℝ)
  have hpos : 0 < α - p := sub_pos.mpr hα
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (α - p)) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [hbound, tendsto_atTop.1 hlim C, eventually_ge_atTop (1 : ℕ)] with N hN hlarge hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  change ‖(N : ℝ) ^ α‖ ≤ C * ‖(((Set.Icc 1 N) ∩ A).ncard : ℝ)‖ at hN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _), Real.norm_natCast] at hN
  apply integer_power_of_density hk
  change (N : ℝ) ^ p ≤ (((Set.Icc 1 N) ∩ A).ncard : ℝ)
  apply (mul_le_mul_iff_right₀ hC).mp
  calc
    C * (N : ℝ) ^ p ≤ (N : ℝ) ^ (α - p) * (N : ℝ) ^ p :=
      mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ) ^ α := by rw [← Real.rpow_add hNpos, sub_add_cancel]
    _ ≤ C * (((Set.Icc 1 N) ∩ A).ncard : ℝ) := hN

/-- The original Sidon density claim implies the integer bounds with constant one. -/
theorem normalized_integer_bound_of_erdos39 (h : Erdos39Claim) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧ ∀ k : ℕ, 2 < k →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, N ^ (k - 2) ≤ ((Set.Icc 1 N) ∩ A).ncard ^ (2 * k) := by
  obtain ⟨A, hA, hSidon, hdense⟩ := h
  refine ⟨A, hA, hSidon, fun k hk => ?_⟩
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hε : 0 < 1 / (2 * (k : ℝ)) := by positivity
  have hinv : 1 / (2 * (k : ℝ)) < 1 / (k : ℝ) :=
    one_div_lt_one_div_of_lt hkpos (by linarith)
  exact integer_bound_of_stronger_bigO hk (sub_lt_sub_left hinv _) (hdense _ hε)

/-- The converse to the formalized bridge from integer bounds to the original problem. -/
theorem integer_core_of_erdos39 (h : Erdos39Claim) :
    OMA.R_Erdos39_erdos_39_R3.H2 := by
  obtain ⟨A, hA, hSidon, hdense⟩ := normalized_integer_bound_of_erdos39 h
  refine ⟨A, hA, hSidon, fun k hk => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hdense k hk
  refine ⟨1, N₀, fun N hN => ?_⟩
  simpa using hN₀ N hN

end OMA.Erdos39SidonNative

#print axioms OMA.Erdos39SidonNative.integer_core_of_erdos39
