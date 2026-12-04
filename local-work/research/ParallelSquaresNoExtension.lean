import Mathlib

/-!
# An integer nonextension certificate

An integer shift taking the vertices of the concrete cube with base 100 and
generators 2400, 4389, 8736 to squares is necessarily zero. This checks one
integer cube rather than deciding existence in dimension four.
-/

namespace SquareCubes782

/-- The four tested corners suffice to recover the initial square root. -/
private theorem bounded_difference_check :
    ∀ d : Fin 49, 0 < d.val →
      let x := (2400 / d.val - d.val) / 2
      Nat.sqrt (x ^ 2 + 2400) ^ 2 = x ^ 2 + 2400 →
      Nat.sqrt (x ^ 2 + 4389) ^ 2 = x ^ 2 + 4389 →
      Nat.sqrt (x ^ 2 + 15525) ^ 2 = x ^ 2 + 15525 →
      x = 10 := by
  decide +kernel

private theorem square_test_of_eq {a b : ℕ} (h : a ^ 2 = b) :
    Nat.sqrt b ^ 2 = b := by rw [← h, Nat.sqrt_eq']

/-- Four square-root constraints on the shifted cube force the initial root. -/
private theorem original_root {x y z w : ℕ}
    (hy : y ^ 2 = x ^ 2 + 2400) (hz : z ^ 2 = x ^ 2 + 4389)
    (hw : w ^ 2 = x ^ 2 + 15525) : x = 10 := by
  have hxy : x < y := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    omega
  let d : ℕ := y - x
  have hdpos : 0 < d := by dsimp [d]; omega
  have hdiff : (y + x) * d = 2400 := by
    dsimp [d]
    rw [← Nat.pow_two_sub_pow_two, hy]
    omega
  have hdprod : d * d ≤ 2400 := by
    rw [← hdiff]
    apply Nat.mul_le_mul_right
    dsimp [d]
    omega
  have hdlt : d < 49 := by
    by_contra! h
    have hm : 49 * 49 ≤ d * d := Nat.mul_le_mul h h
    omega
  have hdiv : 2400 / d = y + x := by
    rw [← hdiff, Nat.mul_div_cancel _ hdpos]
  have hx : (2400 / d - d) / 2 = x := by
    rw [hdiv]
    dsimp [d]
    omega
  have h := bounded_difference_check ⟨d, hdlt⟩ hdpos
  dsimp only at h
  rw [hx] at h
  exact h (square_test_of_eq hy) (square_test_of_eq hz) (square_test_of_eq hw)

private theorem abs_square (a : ℤ) : (a.natAbs : ℤ) ^ 2 = a ^ 2 := by
  simpa only [pow_two, Int.natCast_mul] using Int.natAbs_mul_self

/-- An integer shift making these four vertices square has to be zero. -/
theorem shift_eq_zero {k x y z w : ℤ}
    (hx : x ^ 2 = 100 + k) (hy : y ^ 2 = 2500 + k)
    (hz : z ^ 2 = 4489 + k) (hw : w ^ 2 = 15625 + k) : k = 0 := by
  have hy' : y.natAbs ^ 2 = x.natAbs ^ 2 + 2400 := by
    exact_mod_cast (show (y.natAbs : ℤ) ^ 2 = (x.natAbs : ℤ) ^ 2 + 2400 by
      rw [abs_square, abs_square]; omega)
  have hz' : z.natAbs ^ 2 = x.natAbs ^ 2 + 4389 := by
    exact_mod_cast (show (z.natAbs : ℤ) ^ 2 = (x.natAbs : ℤ) ^ 2 + 4389 by
      rw [abs_square, abs_square]; omega)
  have hw' : w.natAbs ^ 2 = x.natAbs ^ 2 + 15525 := by
    exact_mod_cast (show (w.natAbs : ℤ) ^ 2 = (x.natAbs : ℤ) ^ 2 + 15525 by
      rw [abs_square, abs_square]; omega)
  have h10 := original_root hy' hz' hw'
  have hh := abs_square x
  rw [h10] at hh
  norm_num at hh
  omega

private def intGenerator (i : Fin 3) : ℤ := ![2400, 4389, 8736] i

/-- The concrete integer cube has no nonzero fourth integer generator. -/
theorem no_integer_extension (k : ℤ) (hk : k ≠ 0) :
    ¬ (∀ s : Finset (Fin 3), ∃ q : ℤ, q ^ 2 = 100 + k + ∑ i ∈ s, intGenerator i) := by
  intro h
  obtain ⟨x, hx⟩ := h ∅
  obtain ⟨y, hy⟩ := h {0}
  obtain ⟨z, hz⟩ := h {1}
  obtain ⟨w, hw⟩ := h Finset.univ
  apply hk
  apply shift_eq_zero (x := x) (y := y) (z := z) (w := w)
  · simpa using hx
  · have hy' : y ^ 2 = 100 + k + 2400 := by
      simpa [intGenerator] using hy
    omega
  · have hz' : z ^ 2 = 100 + k + 4389 := by
      simpa [intGenerator] using hz
    omega
  · have hw' : w ^ 2 = 100 + k + (2400 + 4389 + 8736) := by
      simpa [intGenerator, Fin.sum_univ_three] using hw
    omega

#print axioms shift_eq_zero
#print axioms no_integer_extension

end SquareCubes782
