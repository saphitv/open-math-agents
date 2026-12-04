import Mathlib

/-! The square values of the first Cuban-prime polynomial. -/
namespace CubanSquares

/-- The difference between the consecutive cubes `(k+1)^3` and `k^3`. -/
def value (k : ℕ) : ℕ := 3 * k ^ 2 + 3 * k + 1

theorem value_add_cube (k : ℕ) : value k + k ^ 3 = (k + 1) ^ 3 := by
  unfold value
  ring

/-- Square indices and their square roots from positive powers of the Pell unit. -/
def squarePair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let (k, s) := squarePair n
    (7 * k + 4 * s + 3, 12 * k + 7 * s + 6)

private theorem step {k s : ℕ} (hs : s ^ 2 = value k) :
    (12 * k + 7 * s + 6) ^ 2 = value (7 * k + 4 * s + 3) := by
  have hs' : (s : ℤ) ^ 2 = 3 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1 := by
    unfold value at hs
    exact_mod_cast hs
  suffices h : (12 * (k : ℤ) + 7 * (s : ℤ) + 6) ^ 2 =
      3 * (7 * (k : ℤ) + 4 * (s : ℤ) + 3) ^ 2 + 3 * (7 * (k : ℤ) + 4 * (s : ℤ) + 3) + 1 by
    unfold value
    exact_mod_cast h
  linear_combination hs'

theorem squarePair_correct (n : ℕ) : (squarePair n).2 ^ 2 = value (squarePair n).1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases h : squarePair n with
    | mk k s =>
      have hks : s ^ 2 = value k := by simpa only [h] using ih
      simpa only [squarePair, h] using step hks

/-- Multiplication by `7 - 4√3`, translated to a strictly smaller natural index. -/
private theorem descend {k s : ℕ} (hk : 2 ≤ k) (hs : s ^ 2 = value k) :
    ∃ a b : ℕ, a < k ∧ b ^ 2 = value a ∧
      (7 * a + 4 * b + 3, 12 * a + 7 * b + 6) = (k, s) := by
  have hs' : (s : ℤ) ^ 2 = 3 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1 := by
    unfold value at hs
    exact_mod_cast hs
  let u : ℤ := 2 * (s : ℤ)
  let v : ℤ := 2 * (k : ℤ) + 1
  have hpell : u ^ 2 - 3 * v ^ 2 = 1 := by
    dsimp [u, v]
    linear_combination 4 * hs'
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 5 ≤ v := by
    have h : 2 ≤ (k : ℤ) := by exact_mod_cast hk
    dsimp [v]
    omega
  have hv2 : 25 ≤ v ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ v - 5 by omega) (show 0 ≤ v + 5 by omega)]
  have hleft : 4 * u < 7 * v := by
    by_contra! he
    have hm := mul_nonneg (show 0 ≤ 4 * u - 7 * v by omega)
      (show 0 ≤ 4 * u + 7 * v by omega)
    nlinarith only [hm, hpell, hv2]
  have hright : 12 * v < 7 * u := by
    by_contra! he
    have hm := mul_nonneg (show 0 ≤ 12 * v - 7 * u by omega)
      (show 0 ≤ 12 * v + 7 * u by omega)
    nlinarith only [hm, hpell, sq_nonneg v]
  have hdrop : 3 * v < 2 * u := by
    by_contra! he
    have hm := mul_nonneg (show 0 ≤ 3 * v - 2 * u by omega)
      (show 0 ≤ 3 * v + 2 * u by omega)
    nlinarith only [hm, hpell, sq_nonneg v]
  dsimp [u, v] at hleft hright hdrop
  let A : ℤ := 7 * (k : ℤ) - 4 * (s : ℤ) + 3
  let B : ℤ := 7 * (s : ℤ) - 12 * (k : ℤ) - 6
  have hA : 0 ≤ A := by dsimp [A]; omega
  have hB : 0 ≤ B := by dsimp [B]; omega
  let a : ℕ := A.toNat
  let b : ℕ := B.toNat
  have ha : (a : ℤ) = A := Int.toNat_of_nonneg hA
  have hb : (b : ℤ) = B := Int.toNat_of_nonneg hB
  have hlt : (a : ℤ) < (k : ℤ) := by
    rw [ha]
    dsimp [A]
    omega
  have hsq : (b : ℤ) ^ 2 = 3 * (a : ℤ) ^ 2 + 3 * (a : ℤ) + 1 := by
    rw [ha, hb]
    dsimp [A, B]
    linear_combination hs'
  have hf : 7 * (a : ℤ) + 4 * (b : ℤ) + 3 = (k : ℤ) := by
    rw [ha, hb]
    dsimp [A, B]
    ring
  have hg : 12 * (a : ℤ) + 7 * (b : ℤ) + 6 = (s : ℤ) := by
    rw [ha, hb]
    dsimp [A, B]
    ring
  refine ⟨a, b, ?_, ?_, Prod.ext ?_ ?_⟩
  · exact_mod_cast hlt
  · unfold value
    exact_mod_cast hsq
  · change 7 * a + 4 * b + 3 = k
    exact_mod_cast hf
  · change 12 * a + 7 * b + 6 = s
    exact_mod_cast hg

/-- Every square value occurs in the recurrence, including the index zero. -/
theorem square_iff (k s : ℕ) :
    s ^ 2 = value k ↔ ∃ n : ℕ, squarePair n = (k, s) := by
  constructor
  · induction k using Nat.strong_induction_on generalizing s with
    | h k ih =>
      intro hs
      by_cases hk0 : k = 0
      · subst k
        have hpow : s ^ 2 = 1 := by simpa [value] using hs
        have hlt : s < 2 := by
          by_contra! h
          have hm := Nat.mul_le_mul h h
          nlinarith only [hm, hpow]
        have hne : s ≠ 0 := by
          intro h
          simp [h] at hpow
        have he : s = 1 := by omega
        exact ⟨0, by simp [squarePair, he]⟩
      by_cases hk1 : k = 1
      · subst k
        have hpow : s ^ 2 = 7 := by simpa [value] using hs
        have hlt : s < 3 := by
          by_contra! h
          have hm := Nat.mul_le_mul h h
          nlinarith only [hm, hpow]
        interval_cases s <;> norm_num at hpow
      obtain ⟨a, b, hab, hsab, hf⟩ := descend (by omega) hs
      obtain ⟨n, hn⟩ := ih a hab b hsab
      exact ⟨n + 1, by simpa [squarePair, hn] using hf⟩
  · rintro ⟨n, hn⟩
    simpa [hn] using squarePair_correct n

/-- The index grows by more than a factor thirteen at each step. -/
theorem squarePair_gap (n : ℕ) : 13 * (squarePair n).1 < (squarePair (n + 1)).1 := by
  cases h : squarePair n with
  | mk k s =>
    have hs : s ^ 2 = value k := by simpa [h] using squarePair_correct n
    have hgt : 3 * k < 2 * s := by
      by_contra! hle
      have hm := Nat.mul_le_mul hle hle
      unfold value at hs
      nlinarith only [hm, hs]
    simp [squarePair, h]
    omega

theorem first_indices :
    (squarePair 1).1 = 7 ∧ (squarePair 2).1 = 104 ∧ (squarePair 3).1 = 1455 := by
  decide

#print axioms square_iff
#print axioms squarePair_gap
#print axioms first_indices
end CubanSquares
