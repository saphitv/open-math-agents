import Mathlib
namespace OMA.S_oeis_a018188
lemma selfridge_first {n : ℕ} (odd : Odd n) (hr : n % 5 = 2 ∨ n % 5 = 3) :
    jacobiSym 5 n = -1 ∧ ¬ IsSquare n := by
  have hs : jacobiSym (n : ℤ) 5 = -1 := by
    rw [jacobiSym.mod_left]
    change jacobiSym ((n : ℤ) % 5) 5 = -1
    have hh : (n : ℤ) % 5 = 2 ∨ (n : ℤ) % 5 = 3 := by
      rcases hr with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    rcases hh with h | h <;> rw [h] <;> norm_num
  constructor
  · exact (jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (by decide) odd).trans hs
  · rintro ⟨q, rfl⟩
    rw [Nat.cast_mul, jacobiSym.mul_left] at hs
    nlinarith [sq_nonneg (jacobiSym (q : ℤ) 5)]
#print axioms selfridge_first
end OMA.S_oeis_a018188
