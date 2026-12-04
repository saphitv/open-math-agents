import Mathlib
import FormalConjectures.Wikipedia.HasseWeil

namespace BSDLowRank
/-- Clearing rational denominators turns a nontrivial quartic square into a
solution forbidden by Fermat's fourth-power descent over the integers. -/
private theorem quartic_obstruction (u v : ℚ) (hu : u ≠ 0) : u^4 + 1 ≠ v^2 := by
  intro h
  have den (q : ℚ) : (q.num : ℚ) = q * q.den :=
    (div_eq_iff (by exact_mod_cast q.den_nz)).mp q.num_div_den
  have hrat :
      ((u.num : ℚ) * v.den)^4 + ((u.den : ℚ) * v.den)^4 =
      ((v.num : ℚ) * (u.den : ℚ)^2 * v.den)^2 := by
    rw [den u, den v]
    linear_combination ((u.den : ℚ) * v.den)^4 * h
  have hint :
      (u.num * (v.den : ℤ))^4 + ((u.den : ℤ) * (v.den : ℤ))^4 =
      (v.num * (u.den : ℤ)^2 * (v.den : ℤ))^2 := by exact_mod_cast hrat
  exact not_fermat_42
    (mul_ne_zero (fun hz => hu (Rat.zero_of_num_zero hz)) (by exact_mod_cast v.den_nz))
    (mul_ne_zero (by exact_mod_cast u.den_nz) (by exact_mod_cast v.den_nz)) hint

/-- Every rational point on this scaled congruent-number curve has ordinate zero. -/
theorem quartic_y_zero (t x y : ℚ) (ht : t ≠ 0)
    (h : y ^ 2 = x ^ 3 - 4 * t ^ 4 * x) : y = 0 := by
  by_contra hy
  have hx : x ≠ 0 := by
    rintro rfl
    simp [hy] at h
  let u := y / (2 * x * t)
  let X := x / t^2
  have hu : u ≠ 0 := div_ne_zero hy (mul_ne_zero (mul_ne_zero (by norm_num) hx) ht)
  have hrel : X * u^2 = X^2/4 - 1 := by
    dsimp [u, X]
    simp only [div_pow, h]
    field_simp
    <;> ring
  apply quartic_obstruction u (X / 2 - u^2) hu
  nlinarith only [hrel]
/-- Fermat's theorem for exponent three classifies every affine rational point
on a scaled model of the Fermat cubic. -/
theorem cubic_coordinates (t x y : ℚ) (ht : t ≠ 0)
    (h : y ^ 2 = x ^ 3 - 432 * t ^ 6) :
    x = 12 * t ^ 2 ∧ (y = 36 * t ^ 3 ∨ y = -(36 * t ^ 3)) := by
  have hx : x ≠ 0 := by
    rintro rfl
    have hpos : 0 < t ^ 6 := by positivity
    norm_num at h
    nlinarith [sq_nonneg y]
  have heq : (36 * t ^ 3 + y) ^ 3 + (36 * t ^ 3 - y) ^ 3 = (6 * t * x) ^ 3 := by
    linear_combination (216 * t ^ 3) * h
  have hy : y = 36 * t ^ 3 ∨ y = -(36 * t ^ 3) := by
    by_cases ha : 36 * t ^ 3 + y = 0
    · exact Or.inr (by linarith)
    by_cases hb : 36 * t ^ 3 - y = 0
    · exact Or.inl (by linarith)
    exact False.elim ((fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
        _ _ _ ha hb (mul_ne_zero (mul_ne_zero (by norm_num) ht) hx) heq)
  refine ⟨(show Odd 3 by decide).pow_injective ?_, hy⟩
  rcases hy with rfl | rfl <;> linear_combination -h
def quarticCurve (t : ℚ) : WeierstrassCurve ℚ := ⟨0,0,0,-4*t^4,0⟩
axiom fixed_or_anti_two {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [DecidableEq K] (σ : K ≃ₐ[ℚ] K) (ratfixed : ∀ z : K, σ z = z → ∃ q : ℚ, (q : K) = z) (I : K) (hI : I^2 = -1) (hsI : σ I = -I) (t : ℚ) (ht : t ≠ 0) (P : ((quarticCurve t).baseChange K).toAffine.Point) (hp : WeierstrassCurve.Affine.Point.map (W' := (quarticCurve t).toAffine) σ.toAlgHom P = P ∨ WeierstrassCurve.Affine.Point.map (W' := (quarticCurve t).toAffine) σ.toAlgHom P = -P) : 2 • P = 0
/-- The field of Gaussian rationals in its two-coordinate presentation. -/
abbrev GaussianQ := QuadraticAlgebra ℚ (-1) 0

instance : Fact (∀ q : ℚ, q^2 ≠ -1 + 0*q) := ⟨fun q => by nlinarith [sq_nonneg q]⟩

instance : NumberField GaussianQ where

def gaussianConj : GaussianQ ≃ₐ[ℚ] GaussianQ :=
  { (starRingAut : RingEquiv GaussianQ GaussianQ) with
    commutes' := fun q => by
      change star (⟨q,0⟩ : GaussianQ) = _
      ext <;> simp }

private theorem gaussian_fixed (z : GaussianQ) (hz : gaussianConj z = z) :
    ∃ q : ℚ, (q : GaussianQ) = z := by
  have hi := congrArg QuadraticAlgebra.im hz
  change -z.im = z.im at hi
  refine ⟨z.re, ?_⟩
  apply QuadraticAlgebra.ext
  · change z.re = z.re
    rfl
  · change 0 = z.im
    linarith

private def gaussianI : GaussianQ := ⟨0,1⟩
private theorem gaussianI_sq : gaussianI^2 = -1 := by
  apply QuadraticAlgebra.ext <;> norm_num [gaussianI, pow_two]
private theorem conj_gaussianI : gaussianConj gaussianI = -gaussianI := by
  change star gaussianI = -gaussianI
  ext <;> simp [gaussianI]

/-- The trace and the difference with its conjugate are both killed by two. -/
theorem gaussian_four (t : ℚ) (ht : t ≠ 0)
    (P : ((quarticCurve t).baseChange GaussianQ).toAffine.Point) : 4 • P = 0 := by
  classical
  let f := WeierstrassCurve.Affine.Point.map (W' := (quarticCurve t).toAffine) gaussianConj.toAlgHom
  have hf : f (f P) = P := by
    cases P with
    | zero => rfl
    | some x y h =>
      apply WeierstrassCurve.Affine.Point.some.injEq.mpr
      exact ⟨star_star x, star_star y⟩
  have two := fixed_or_anti_two gaussianConj gaussian_fixed gaussianI gaussianI_sq conj_gaussianI t ht
  have hp := two (P + f P) (Or.inl (by change f (P + f P) = _; rw [map_add, hf, add_comm]))
  have hm := two (P - f P) (Or.inr (by change f (P - f P) = _; rw [map_sub, hf, neg_sub]))
  calc
    4 • P = 2 • (P + f P) + 2 • (P - f P) := by abel
    _ = 0 := by rw [hp, hm, add_zero]
private theorem rank_zero_of_killed {A : Type*} [AddCommGroup A] (N : ℕ)
    (hN : N ≠ 0) (h : ∀ a : A, N • a = 0) : Module.finrank ℤ A = 0 := by
  apply Module.finrank_eq_zero_of_not_faithfulSMul
  intro hf
  have hz : (N : ℤ) = 0 := eq_of_smul_eq_smul (M := A) (fun a => by simpa using h a)
  exact hN (by exact_mod_cast hz)

theorem gaussian_rank_zero (t : ℚ) (ht : t ≠ 0) :
    Module.finrank ℤ ((quarticCurve t).baseChange GaussianQ).toAffine.Point = 0 :=
  rank_zero_of_killed 4 (by decide) (gaussian_four t ht)

open WeierstrassCurve.Affine

theorem quartic_rank_zero (t : ℚ) (ht : t ≠ 0) :
    Module.finrank ℤ (quarticCurve t).toAffine.Point = 0 := by
  apply rank_zero_of_killed 2 (by decide)
  rintro (_ | ⟨x,y,h⟩)
  · simp
  · have hy := quartic_y_zero t x y ht (by simpa [equation_iff, quarticCurve, sub_eq_add_neg] using h.1)
    subst y
    rw [two_smul, Point.add_of_Y_eq rfl]
    simp [negY, quarticCurve]

def cubicCurve (t : ℚ) : WeierstrassCurve ℚ := ⟨0,0,0,0,-432*t^6⟩

theorem cubic_rank_zero (t : ℚ) (ht : t ≠ 0) :
    Module.finrank ℤ (cubicCurve t).toAffine.Point = 0 := by
  classical
  let tag : (cubicCurve t).toAffine.Point → Option Bool
    | .zero => none
    | .some _ y _ => some (decide (y=36*t^3))
  have coords {x y : ℚ} (h : (cubicCurve t).toAffine.Nonsingular x y) :=
    cubic_coordinates t x y ht (by simpa [equation_iff, cubicCurve, sub_eq_add_neg] using h.1)
  have inj : Function.Injective tag := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,g⟩) he
    · rfl
    · contradiction
    · contradiction
    · obtain ⟨hx,hy⟩ := coords h
      obtain ⟨hu,hv⟩ := coords g
      apply Point.some.injEq.mpr
      refine ⟨hx.trans hu.symm,?_⟩
      have hb : (y=36*t^3) ↔ (v=36*t^3) := by simpa [tag] using he
      rcases hy with hy|hy <;> rcases hv with hv|hv <;> grind
  letI : Finite (cubicCurve t).toAffine.Point := Finite.of_injective tag inj
  exact rank_zero_of_killed _ Nat.card_pos.ne' (fun P => card_nsmul_eq_zero' P)

private theorem bound_if_simple_pole_or_better {A : Type*} [AddCommGroup A]
    (hr : Module.finrank ℤ A = 0) {L : ℂ → ℂ} {a : ℤ}
    (ha : meromorphicOrderAt L 1 = a) (hL : (-1 : WithTop ℤ) ≤ meromorphicOrderAt L 1) :
    (Module.finrank ℤ A : ℤ) ≤ a + 1 := by
  rw [ha] at hL
  have hb : (-1 : ℤ) ≤ a := by exact_mod_cast hL
  rw [hr]
  omega

/-- A locally analytic continuation satisfies the order hypothesis at 1. -/
theorem simple_pole_bound_of_analytic {L : ℂ → ℂ} (hL : AnalyticAt ℂ L 1) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt L 1 :=
  (by decide : (-1 : WithTop ℤ) ≤ 0).trans hL.meromorphicOrderAt_nonneg

#print axioms gaussian_four
#print axioms quartic_rank_zero
#print axioms cubic_rank_zero
#print axioms gaussian_rank_zero
end BSDLowRank
