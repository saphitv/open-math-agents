import Mathlib
open Polynomial

theorem four_irreducible : let y : ℚ[X] := 2*X+1;
    Irreducible (X : ℚ[X]) ∧ Irreducible y ∧ Irreducible (y^2+y+1) ∧
    Irreducible (y^6+y^3+1) := by
  let e := algEquivCMulXAddC (2 : ℚ) 1
  have he : e X = 2*X+1 := by simp [e, algEquivCMulXAddC_apply, map_ofNat]
  have h₃ : cyclotomic 3 ℚ = (X^2+X+1 : ℚ[X]) := by
    calc
      _ = _ := cyclotomic_prime_pow_eq_geom_sum (n := 0) Nat.prime_three
      _ = _ := by simp [Finset.sum_range_succ]; ring
  have h₉ : cyclotomic 9 ℚ = (X^6+X^3+1 : ℚ[X]) := by
    calc
      _ = _ := cyclotomic_prime_pow_eq_geom_sum (n := 1) Nat.prime_three
      _ = _ := by simp [Finset.sum_range_succ]; ring
  refine ⟨irreducible_X, ?_, ?_, ?_⟩
  · simpa only [he] using (MulEquiv.irreducible_iff e).2 (irreducible_X (R := ℚ))
  · simpa only [h₃, map_add, map_pow, map_one, he] using
      (MulEquiv.irreducible_iff e).2 (cyclotomic.irreducible_rat (n := 3) (by decide))
  · simpa only [h₉, map_add, map_pow, map_one, he] using
      (MulEquiv.irreducible_iff e).2 (cyclotomic.irreducible_rat (n := 9) (by decide))
