import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace OMA.A262880ZeroResidueDensity

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def cubicForm (b c x y z : F) : F :=
  x ^ 3 + b * y ^ 3 + c * z ^ 3

/-- The deviation from the expected square-plus-three-cube count over the field. -/
def bias (b c v : F) : ℤ :=
  ∑ x : F, ∑ y : F, ∑ z : F, quadraticChar F (v - cubicForm b c x y z)

theorem bias_scale (b c v : F) (r : Fˣ) :
    bias b c ((r : F) ^ 3 * v) = (quadraticChar F (r : F)) ^ 3 * bias b c v := by
  let f := fun v x y z : F => quadraticChar F (v - cubicForm b c x y z)
  let t := fun x : F => (r : F) * x
  have ht : Function.Bijective t := Units.mulLeft_bijective r
  have htwist (x y z : F) :
      f ((r : F) ^ 3 * v) (t x) (t y) (t z) = (quadraticChar F (r : F)) ^ 3 * f v x y z := by
    have he : (r : F) ^ 3 * v - cubicForm b c (t x) (t y) (t z) =
        (r : F) ^ 3 * (v - cubicForm b c x y z) := by
      dsimp [cubicForm, t]
      ring
    change quadraticChar F _ = _ * quadraticChar F _
    rw [he, map_mul, map_pow]
  let V := (r : F) ^ 3 * v
  have hperm : (∑ x : F, ∑ y : F, ∑ z : F, f V (t x) (t y) (t z)) =
      ∑ x : F, ∑ y : F, ∑ z : F, f V x y z := by
    calc
      _ = ∑ x : F, ∑ y : F, ∑ z : F, f V x (t y) (t z) :=
        Fintype.sum_bijective t ht _ _ fun _ => rfl
      _ = ∑ x : F, ∑ y : F, ∑ z : F, f V x y (t z) := by
        apply sum_congr rfl
        intro x _
        exact Fintype.sum_bijective t ht _ _ fun _ => rfl
      _ = _ := by
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        exact Fintype.sum_bijective t ht _ _ fun _ => rfl
  change (∑ x : F, ∑ y : F, ∑ z : F, f V x y z) =
    (quadraticChar F (r : F)) ^ 3 * ∑ x : F, ∑ y : F, ∑ z : F, f v x y z
  rw [← hperm]
  simp only [V, htwist, mul_sum]

private theorem bias_zero (hF : ringChar F ≠ 2) (b c : F) : bias b c 0 = 0 := by
  obtain ⟨r, hr⟩ := quadraticChar_exists_neg_one' hF
  have h := bias_scale b c 0 r
  simp only [mul_zero, hr] at h
  norm_num at h
  omega

/-- At every residue, the count differs from the expected cubic power of the field
size by the quadratic-character sum `bias`. -/
theorem square_cubic_count (hF : ringChar F ≠ 2) (b c v : F) :
    (∑ x : F, ∑ y : F, ∑ z : F,
      ({u : F | u ^ 2 = v - cubicForm b c x y z}.toFinset.card : ℤ)) =
      bias b c v + (Fintype.card F : ℤ) ^ 3 := by
  simp only [quadraticChar_card_sqrts hF, sum_add_distrib, bias, sum_const, card_univ, nsmul_eq_mul]
  ring

private theorem card_cubic_image_ge (t : F) (ht : t ≠ 0) :
    Fintype.card F - 1 ≤ 3 * ((univ.erase (0 : F)).image (fun r => t * r ^ 3)).card := by
  let s : Finset F := univ.erase 0
  let f := fun r => t * r ^ 3
  have hs : s.card = Fintype.card F - 1 := by simp [s]
  rw [← hs]
  calc
    s.card = ∑ y ∈ s.image f, (s.filter (fun r => f r = y)).card := card_eq_sum_card_image f s
    _ ≤ ∑ _y ∈ s.image f, 3 := by
      apply sum_le_sum
      intro y _
      have hcard : (Polynomial.nthRootsFinset 3 (t⁻¹ * y)).card ≤ 3 := by
        rw [Polynomial.nthRootsFinset_def]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
      apply (card_le_card (t := Polynomial.nthRootsFinset 3 (t⁻¹ * y)) ?_).trans hcard
      intro r hr
      have he : t * r ^ 3 = y := (mem_filter.mp hr).2
      exact (Polynomial.mem_nthRootsFinset (by decide) _).mpr
        (by rw [← he, ← mul_assoc, inv_mul_cancel₀ ht, one_mul])
    _ = _ := by simp [f, s, mul_comm]

/-- Homogeneity converts a second-moment estimate over the field into a
pointwise estimate for every nonzero target. The modulus enters only
through the number of nonzero elements. -/
theorem pointwise_bias_sq_le_second_moment (b c v : F) (hv : v ≠ 0) :
    ((Fintype.card F - 1 : ℕ) : ℤ) * bias b c v ^ 2 ≤
      3 * ∑ t : F, bias b c t ^ 2 := by
  let orbit := (univ.erase (0 : F)).image (fun r => v * r ^ 3)
  have hcard : ((Fintype.card F - 1 : ℕ) : ℤ) ≤ 3 * (orbit.card : ℤ) := by
    exact_mod_cast card_cubic_image_ge v hv
  have hord (t : F) (ht : t ∈ orbit) : bias b c t ^ 2 = bias b c v ^ 2 := by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    have hr₀ := (mem_erase.mp hr).1
    have hs := bias_scale b c v (Units.mk0 r hr₀)
    change bias b c (r ^ 3 * v) = (quadraticChar F r) ^ 3 * bias b c v at hs
    rw [mul_comm v, hs, mul_pow]
    have hq : ((quadraticChar F r) ^ 3) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm 3 2, pow_mul, quadraticChar_sq_one hr₀, one_pow]
    rw [hq, one_mul]
  have hs : (orbit.card : ℤ) * bias b c v ^ 2 ≤ ∑ t : F, bias b c t ^ 2 := by
    calc
      _ = ∑ _t ∈ orbit, bias b c v ^ 2 := by simp
      _ = ∑ t ∈ orbit, bias b c t ^ 2 := by
        apply sum_congr rfl
        exact fun t ht => (hord t ht).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  calc
    _ ≤ (3 * (orbit.card : ℤ)) * bias b c v ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = 3 * ((orbit.card : ℤ) * bias b c v ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by decide)

/-- At the zero residue, the count for one square and three weighted cubes
over an odd finite field is exactly the expected cubic power of its size. -/
theorem square_cubic_zero_count (hF : ringChar F ≠ 2) (b c : F) :
    (∑ x : F, ∑ y : F, ∑ z : F,
      ({u : F | u ^ 2 = -cubicForm b c x y z}.toFinset.card : ℤ)) =
      (Fintype.card F : ℤ) ^ 3 := by
  simpa only [zero_sub, bias_zero hF, zero_add] using square_cubic_count hF b c 0

private theorem quadratic_correlation (hF : ringChar F ≠ 2) (a b : F) :
    (∑ t : F, quadraticChar F (t - a) * quadraticChar F (t - b)) =
      (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
  by_cases h : a = b
  · subst b
    have hp (t : F) : quadraticChar F (t - a) * quadraticChar F (t - a) =
        1 - (if t = a then 1 else 0) := by
      by_cases ht : t = a
      · simp [ht]
      · rw [← pow_two, quadraticChar_sq_one (sub_ne_zero.mpr ht)]
        simp [ht]
    simp_rw [hp]
    simp [sum_sub_distrib]
  · let e := fun t : F => 1 + (b - a) / (t - b)
    have he : Function.Bijective e := by
      have hb : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      simpa only [Function.comp_def, e, div_eq_mul_inv, sub_eq_add_neg, Units.val_mk0] using
        (AddGroup.addLeft_bijective (1 : F)).comp
          ((Units.mulLeft_bijective (Units.mk0 (b - a) hb)).comp
            (inv_bijective.comp (AddGroup.addRight_bijective (-b))))
    have hsum : (∑ t : F, quadraticChar F (e t)) = (∑ t : F, quadraticChar F t) :=
      Fintype.sum_bijective e he _ _ (fun _ => rfl)
    have hp (t : F) : quadraticChar F (t - a) * quadraticChar F (t - b) =
        quadraticChar F (e t) - (if t = b then 1 else 0) := by
      by_cases ht : t = b
      · simp [ht, e]
      · have ht₀ : t - b ≠ 0 := sub_ne_zero.mpr ht
        have hs : e t * (t - b) = t - a := by
          rw [show e t = 1 + (b - a) / (t - b) from rfl, add_mul, one_mul, div_mul_cancel₀ _ ht₀]
          ring
        rw [← hs, map_mul, mul_assoc, ← pow_two, quadraticChar_sq_one ht₀, mul_one]
        simp [ht]
    simp_rw [hp]
    rw [sum_sub_distrib, hsum, quadraticChar_sum_zero hF]
    simp [h]

private def tripleCubic (b c : F) (u : F × F × F) : F :=
  cubicForm b c u.1 u.2.1 u.2.2

/-- The number of ordered pairs of triples taking the same cubic-form value. -/
def cubicEnergy (b c : F) : ℤ :=
  ∑ u : F × F × F, ∑ v : F × F × F,
    if tripleCubic b c u = tripleCubic b c v then 1 else 0

theorem cubicEnergy_eq (b c : F) :
    cubicEnergy b c = ∑ u : F × F × F, ∑ v : F × F × F,
      if u.1 ^ 3 + b * u.2.1 ^ 3 + c * u.2.2 ^ 3 =
        v.1 ^ 3 + b * v.2.1 ^ 3 + c * v.2.2 ^ 3 then 1 else 0 := rfl

/-- The bias second moment is exactly the cubic-form collision count,
with the expected uniform count subtracted. -/
theorem bias_second_moment (hF : ringChar F ≠ 2) (b c : F) :
    (∑ t : F, bias b c t ^ 2) =
      (Fintype.card F : ℤ) * cubicEnergy b c - (Fintype.card F : ℤ) ^ 6 := by
  let f := tripleCubic b c
  have hb (t : F) : bias b c t =
      ∑ u : F × F × F, quadraticChar F (t - f u) := by
    simp only [Fintype.sum_prod_type, bias, f, tripleCubic]
  have hs : (∑ t : F, bias b c t ^ 2) =
      ∑ u : F × F × F, ∑ v : F × F × F, ∑ t : F,
        quadraticChar F (t - f u) * quadraticChar F (t - f v) := by
    simp_rw [hb, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
  rw [hs]
  simp_rw [quadratic_correlation hF]
  have hp (u v : F × F × F) :
      (if f u = f v then (Fintype.card F : ℤ) else 0) =
        (Fintype.card F : ℤ) * (if f u = f v then 1 else 0) := by split_ifs <;> simp
  simp only [hp, sum_sub_distrib, ← mul_sum, cubicEnergy, f, sum_const, card_univ,
    Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  ring

#print axioms bias_second_moment
#print axioms quadratic_correlation
#print axioms square_cubic_zero_count
#print axioms pointwise_bias_sq_le_second_moment

end OMA.A262880ZeroResidueDensity
