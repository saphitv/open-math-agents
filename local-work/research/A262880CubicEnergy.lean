import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.A262880CubicEnergy

open Finset AddChar Complex

/-- Fourier energy of the push-forward of counting measure by a map modulo M.
This applies to the cube map used in the prime-denominator estimates for H2. -/
theorem complete_sum_energy {M : ℕ} [NeZero M] {T : Type*} [Fintype T] (f : T → ZMod M) :
    (∑ a : ZMod M, ‖∑ x : T, ZMod.stdAddChar (f x * a)‖ ^ 2) =
      (M : ℝ) * ∑ x : T, ∑ y : T, if f x = f y then 1 else 0 := by
  let S := fun a : ZMod M => ∑ x : T, ZMod.stdAddChar (f x * a)
  have hchar (a : ZMod M) : (starRingEnd ℂ) (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
    have hM : 0 < ringChar (ZMod M) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos _
    rw [AddChar.starComp_apply hM, AddChar.inv_apply]
  have hnorm (a : ZMod M) : ((‖S a‖ ^ 2 : ℝ) : ℂ) = S a * S (-a) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    congr 1
    simp only [S, map_sum, hchar, mul_neg]
  have hexpand : (∑ a : ZMod M, S a * S (-a)) =
      ∑ x : T, ∑ y : T, ∑ a : ZMod M,
        ZMod.stdAddChar ((f x - f y) * a) := by
    have hterm (a : ZMod M) : S a * S (-a) =
        ∑ x : T, ∑ y : T, ZMod.stdAddChar ((f x - f y) * a) := by
      unfold S
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [mul_neg, ← map_add_eq_mul]
      congr 1
      ring
    simp_rw [hterm]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
  have horth (x y : T) :
      (∑ a : ZMod M, ZMod.stdAddChar ((f x - f y) * a)) =
        (M : ℂ) * (if f x = f y then 1 else 0) := by
    by_cases he : f x = f y
    · simp [he, ZMod.card]
    · rw [if_neg he, mul_zero]
      simpa only [AddChar.mulShift_apply, mul_comm] using
        sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M (sub_ne_zero.mpr he))
  have hc : (∑ a : ZMod M, ((‖S a‖ ^ 2 : ℝ) : ℂ)) =
      (M : ℂ) * ∑ x : T, ∑ y : T, if f x = f y then 1 else 0 := by
    simp only [hnorm, hexpand, horth, mul_sum]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using hc

private theorem card_cube_fiber {p : ℕ} [Fact p.Prime] (a y : ZMod p) (ha : a ≠ 0)
    (s : Finset (ZMod p)) :
    (s.filter (fun x => a * x ^ 3 = y)).card ≤ 3 := by
  have hcard : (Polynomial.nthRootsFinset 3 (a⁻¹ * y)).card ≤ 3 := by
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  apply (card_le_card (t := Polynomial.nthRootsFinset 3 (a⁻¹ * y)) ?_).trans hcard
  intro x hx
  have he := (mem_filter.mp hx).2
  exact (Polynomial.mem_nthRootsFinset (by decide) _).mpr
    (by rw [← he, ← mul_assoc, inv_mul_cancel₀ ha, one_mul])

/-- A square-root bound for complete cubic sums at nonzero prime
frequencies, deduced from Fourier orthogonality and cubic orbit size. -/
theorem complete_cubic_norm_sq_le {p : ℕ} [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    ‖∑ x : ZMod p, ZMod.stdAddChar (x ^ 3 * a)‖ ^ 2 ≤ 12 * (p : ℝ) := by
  let S := fun b : ZMod p => ∑ x : ZMod p, ZMod.stdAddChar (x ^ 3 * b)
  let U : Finset (ZMod p) := univ.erase 0
  let orbit := U.image (fun x => a * x ^ 3)
  have hU : U.card = p - 1 := by simp [U, ZMod.card]
  have hcard : U.card ≤ orbit.card * 3 := by
    calc
      _ = ∑ y ∈ orbit, (U.filter (fun x => a * x ^ 3 = y)).card :=
        card_eq_sum_card_image _ _
      _ ≤ ∑ _y ∈ orbit, 3 := sum_le_sum fun y _ => card_cube_fiber a y ha U
      _ = _ := by simp [mul_comm]
  have hS (x : ZMod p) (hx : x ≠ 0) : S (a * x ^ 3) = S a := by
    let m := fun y : ZMod p => x * y
    have hm : Function.Bijective m := Units.mulLeft_bijective (Units.mk0 x hx)
    change (∑ y : ZMod p, ZMod.stdAddChar (y ^ 3 * (a * x ^ 3))) =
      ∑ y : ZMod p, ZMod.stdAddChar (y ^ 3 * a)
    refine Fintype.sum_bijective m hm _ _ fun y => ?_
    congr 1
    dsimp [m]
    ring
  have hsub : orbit ⊆ U := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    exact mem_erase.mpr ⟨mul_ne_zero ha (pow_ne_zero _ (mem_erase.mp hr).1), mem_univ _⟩
  have hmass : (orbit.card : ℝ) * ‖S a‖ ^ 2 ≤ ∑ b ∈ U, ‖S b‖ ^ 2 := by
    calc
      _ = ∑ _b ∈ orbit, ‖S a‖ ^ 2 := by simp [nsmul_eq_mul]
      _ = ∑ b ∈ orbit, ‖S b‖ ^ 2 := by
        apply sum_congr rfl
        intro b hb
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
        rw [hS r (mem_erase.mp hr).1]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hfiber (x : ZMod p) :
      (∑ y : ZMod p, if x ^ 3 = y ^ 3 then (1 : ℝ) else 0) ≤ 3 := by
    have h := card_cube_fiber 1 (x ^ 3) one_ne_zero (univ : Finset (ZMod p))
    rw [← Nat.cast_le (α := ℝ)] at h
    simpa only [one_mul, Nat.cast_ofNat, sum_boole, eq_comm] using h
  have htotal : (∑ b : ZMod p, ‖S b‖ ^ 2) ≤ (3 : ℝ) * p ^ 2 := by
    rw [show (∑ b : ZMod p, ‖S b‖ ^ 2) = (p : ℝ) *
      ∑ x : ZMod p, ∑ y : ZMod p, if x ^ 3 = y ^ 3 then 1 else 0 from
        complete_sum_energy (fun x : ZMod p => x ^ 3)]
    calc
      _ ≤ (p : ℝ) * ∑ _x : ZMod p, 3 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hfiber x) (Nat.cast_nonneg _)
      _ = _ := by simp [ZMod.card, nsmul_eq_mul]; ring
  rw [← sum_erase_add univ (fun b => ‖S b‖ ^ 2) (mem_univ (0 : ZMod p))] at htotal
  have hS₀ : S 0 = (p : ℂ) := by simp [S, ZMod.card]
  rw [hS₀, Complex.norm_natCast] at htotal
  have hmass' : (orbit.card : ℝ) * ‖S a‖ ^ 2 ≤ 2 * (p : ℝ) ^ 2 := by
    change _ ≤ ∑ b ∈ univ.erase (0 : ZMod p), ‖S b‖ ^ 2 at hmass
    linarith
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hcard' : (p : ℝ) - 1 ≤ (orbit.card : ℝ) * 3 := by
    rw [hU] at hcard
    have hcast : ((p - 1 : ℕ) : ℝ) ≤ (orbit.card : ℝ) * 3 := by exact_mod_cast hcard
    simpa only [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one] using hcast
  have hc : (p : ℝ) - 1 > 0 := by linarith
  change ‖S a‖ ^ 2 ≤ 12 * (p : ℝ)
  apply (mul_le_mul_iff_left₀ hc).mp
  calc
    _ ≤ ‖S a‖ ^ 2 * ((orbit.card : ℝ) * 3) := mul_le_mul_of_nonneg_left hcard' (sq_nonneg _)
    _ = 3 * ((orbit.card : ℝ) * ‖S a‖ ^ 2) := by ring
    _ ≤ 3 * (2 * (p : ℝ) ^ 2) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hpR) (Nat.cast_nonneg (α := ℝ) p)]

/-- At primes where both weights are units, the cubic-form collision
count is at most its uniform main term plus `1728 p^3`. -/
theorem cubic_triple_energy_le {p : ℕ} [Fact p.Prime] (b c : ZMod p) (hb : b ≠ 0) (hc : c ≠ 0) :
    (∑ u : ZMod p × ZMod p × ZMod p, ∑ v : ZMod p × ZMod p × ZMod p,
      if u.1 ^ 3 + b * u.2.1 ^ 3 + c * u.2.2 ^ 3 =
        v.1 ^ 3 + b * v.2.1 ^ 3 + c * v.2.2 ^ 3 then (1 : ℝ) else 0) ≤
      (p : ℝ) ^ 5 + 1728 * (p : ℝ) ^ 3 := by
  let f := fun u : ZMod p × ZMod p × ZMod p => u.1 ^ 3 + b * u.2.1 ^ 3 + c * u.2.2 ^ 3
  let T := fun a : ZMod p => ∑ x : ZMod p × ZMod p × ZMod p, ZMod.stdAddChar (f x * a)
  let S := fun a : ZMod p => ∑ x : ZMod p, ZMod.stdAddChar (x ^ 3 * a)
  let E := ∑ u : ZMod p × ZMod p × ZMod p, ∑ v : ZMod p × ZMod p × ZMod p,
    if f u = f v then (1 : ℝ) else 0
  have hprod (a : ZMod p) : T a = S a * S (b * a) * S (c * a) := by
    unfold T
    simp only [Fintype.sum_prod_type]
    have ht (x y z : ZMod p) : ZMod.stdAddChar (f (x, y, z) * a) =
        ZMod.stdAddChar (x ^ 3 * a) * ZMod.stdAddChar (y ^ 3 * (b * a)) *
          ZMod.stdAddChar (z ^ 3 * (c * a)) := by
      rw [show f (x, y, z) * a = x ^ 3 * a + y ^ 3 * (b * a) + z ^ 3 * (c * a) by
        dsimp [f]; ring, map_add_eq_mul, map_add_eq_mul]
    simp only [ht, ← mul_sum, ← sum_mul]
    rfl
  have hmass (a : ZMod p) (ha : a ≠ 0) : ‖T a‖ ^ 2 ≤ (12 * (p : ℝ)) ^ 3 := by
    rw [hprod]
    simp only [norm_mul, mul_pow]
    have h₁ : ‖S a‖ ^ 2 ≤ 12 * (p : ℝ) := complete_cubic_norm_sq_le a ha
    have h₂ : ‖S (b * a)‖ ^ 2 ≤ 12 * (p : ℝ) := complete_cubic_norm_sq_le _ (mul_ne_zero hb ha)
    have h₃ : ‖S (c * a)‖ ^ 2 ≤ 12 * (p : ℝ) := complete_cubic_norm_sq_le _ (mul_ne_zero hc ha)
    calc
      _ ≤ (12 * (p : ℝ)) * (12 * (p : ℝ)) * (12 * (p : ℝ)) := by gcongr
      _ = _ := by ring
  have hsum : (∑ a ∈ univ.erase (0 : ZMod p), ‖T a‖ ^ 2) ≤
      (p : ℝ) * (12 * (p : ℝ)) ^ 3 := by
    calc
      _ ≤ ∑ _a ∈ univ.erase (0 : ZMod p), (12 * (p : ℝ)) ^ 3 :=
        sum_le_sum fun a ha => hmass a (mem_erase.mp ha).1
      _ = ((p - 1 : ℕ) : ℝ) * (12 * (p : ℝ)) ^ 3 := by
        simp [ZMod.card, nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact_mod_cast Nat.sub_le p 1
  have hzero : T 0 = (p : ℂ) ^ 3 := by simp [T, ZMod.card, Fintype.card_prod]; ring
  have hE : ∑ a : ZMod p, ‖T a‖ ^ 2 = (p : ℝ) * E := complete_sum_energy f
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), hzero, norm_pow, Complex.norm_natCast] at hE
  change E ≤ _
  apply (mul_le_mul_iff_right₀ (show 0 < (p : ℝ) by
    exact_mod_cast (Fact.out : p.Prime).pos)).mp
  linarith only [hE, hsum]

#print axioms cubic_triple_energy_le
#print axioms complete_cubic_norm_sq_le
#print axioms complete_sum_energy

end OMA.A262880CubicEnergy
