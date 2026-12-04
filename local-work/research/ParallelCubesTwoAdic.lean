import Mathlib

namespace OMA.A262880Local

/-- Every number of the form (8n+1) has an odd square root modulo (8\cdot 2^j). -/
private theorem squareRoot_eight_mul_pow (n j : ℕ) :
    ∃ u : ℕ, Odd u ∧ Nat.ModEq (8 * 2 ^ j) (u ^ 2) (8 * n + 1) := by
  induction j with
  | zero =>
      refine ⟨1, ⟨0, by decide⟩, Nat.modEq_iff_dvd.mpr ⟨n, ?_⟩⟩
      push_cast
      ring
  | succ j ih =>
      obtain ⟨u, hu, h⟩ := ih
      obtain ⟨a, ha⟩ := Nat.modEq_iff_dvd.mp h
      let d : ℕ := 2 ^ j
      have ha' : 8 * (n : ℤ) + 1 - (u : ℤ) ^ 2 = 8 * (d : ℤ) * a := by
        dsimp [d]
        push_cast at ha ⊢
        exact ha
      have hmod : 8 * 2 ^ (j + 1) = 16 * d := by
        simp only [pow_succ, d]
        ring
      rw [hmod]
      by_cases he : Even a
      · obtain ⟨b, hb⟩ := he
        refine ⟨u, hu, Nat.modEq_iff_dvd.mpr ⟨b, ?_⟩⟩
        push_cast
        linear_combination ha' + 8 * (d : ℤ) * hb
      · obtain ⟨t, ht⟩ := hu
        have ho : Odd a := Int.not_even_iff_odd.mp he
        obtain ⟨b, hb⟩ := ho
        refine ⟨u + 4*d, ⟨t + 2*d, by omega⟩, Nat.modEq_iff_dvd.mpr ⟨b-t-d, ?_⟩⟩
        push_cast
        have ht' : (u : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
        linear_combination ha' + 8 * (d : ℤ) * hb - 8 * (d : ℤ) * ht'

/-- The 2-adic branch needs no cubes. The same proof works for any coefficients. -/
theorem two_adic_local (n b c k : ℕ) :
    ∃ u x y z : ℕ, Nat.Coprime u 2 ∧
      Nat.ModEq (2 ^ k) (u ^ 2 + 8 * (x ^ 3 + b * y ^ 3 + c * z ^ 3)) (8*n+1) := by
  obtain ⟨u, hu, h⟩ := squareRoot_eight_mul_pow n k
  refine ⟨u, 0, 0, 0, ?_, ?_⟩
  · exact (Nat.coprime_two_right).2 hu
  · simpa using h.of_dvd (show 2^k ∣ 8 * 2^k from dvd_mul_left _ _)

#print axioms two_adic_local
end OMA.A262880Local
