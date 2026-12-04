import Mathlib
namespace OMA.S_mo_452479
lemma positive_sector_in_box {x y X : ℤ}
    (ha : 0 < x - 2*y) (hc : 0 < x + 2*y) (cutoff : |x * (x^2 - 4*y^2)| ≤ X) :
    -X ≤ x ∧ x ≤ X ∧ -X ≤ y ∧ y ≤ X := by
  have hx : 0 < x := by omega
  have hprod : (x - 2*y) * x * (x + 2*y) ≤ X := by
    calc
      _ = x * (x^2 - 4*y^2) := by ring
      _ ≤ _ := (le_abs_self _).trans cutoff
  have hax : x ≤ (x - 2*y) * x := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ x - 2*y by omega) hx.le
  have hxx : x ≤ X := by
    apply (hax.trans _).trans hprod
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ x + 2*y by omega)
      (mul_nonneg ha.le hx.le)
  omega

lemma normalized_odd_factor (p : ℝ) (hp : 2 < p) :
    ((p-1)*(p-2)/p^2) * (p/(p-1))^3 = 1 - 1/(p-1)^2 := by
  have h : p ≠ 0 := by linarith
  have h' : p - 1 ≠ 0 := by linarith
  field_simp
  <;> ring

#print axioms positive_sector_in_box
#print axioms normalized_odd_factor
end OMA.S_mo_452479
