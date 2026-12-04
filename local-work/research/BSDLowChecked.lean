import Mathlib
import FormalConjectures.Wikipedia.HasseWeil

/-!
# Two rank-zero examples for the number-field BSD upper bound

For nonzero rational t the models are rational rescalings of y²=x³−4x and
y²=x³−432. Fermat descent for exponents four and three controls their rational
points. On the first curve over Q(i), conjugation splits twice each point into
a trace and an anti-invariant difference. Both are 2-torsion. The explicit
doubling formulas rule out halves of the three nonzero points of order two.

The rank conclusions are unconditional. The final analytic comparison assumes
the continuation has at worst a simple pole at 1, including the holomorphic case.
-/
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
    field_simp [hx, ht]
    ring
  apply quartic_obstruction u (X / 2 - u^2) hu
  linear_combination hrel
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
open WeierstrassCurve.Affine

/-- The rational square rescalings of the curve for congruent number two. -/
def quarticCurve (t : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -4 * t^4, 0⟩

/-- Rational and anti-invariant points are killed by doubling when the extension
contains a conjugate square root of −1 and has rational fixed field. -/
theorem fixed_or_anti_two {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [DecidableEq K]
    (σ : K ≃ₐ[ℚ] K) (ratfixed : ∀ z : K, σ z = z → ∃ q : ℚ, (q : K) = z)
    (I : K) (hI : I^2 = -1) (hsI : σ I = -I) (t : ℚ) (ht : t ≠ 0)
    (P : ((quarticCurve t).baseChange K).toAffine.Point)
    (hp : Point.map (W' := (quarticCurve t).toAffine) σ.toAlgHom P = P ∨
      Point.map (W' := (quarticCurve t).toAffine) σ.toAlgHom P = -P) :
    (2 : ℕ) • P = 0 := by
  cases P with
  | zero => exact smul_zero _
  | some x y h =>
    have heq := (equation_iff _ _).mp h.1
    have E : y^2 = x^3 - 4*(t:K)^4*x := by
      simpa [quarticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, sub_eq_add_neg]
        using heq
    have hc : (σ x = x ∧ σ y = y) ∨ (σ x = x ∧ σ y = -y) := by
      rw [Point.map_some, Point.neg_some] at hp
      simp only [Point.some.injEq, AlgEquiv.coe_toAlgHom] at hp
      simpa [negY, quarticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map] using hp
    obtain ⟨a, ha⟩ := ratfixed x (hc.elim (·.1) (·.1))
    have hy : y = 0 := by
      rcases hc with hfix | hanti
      · obtain ⟨b,hb⟩ := ratfixed y hfix.2
        rw [← ha, ← hb] at E
        have E' : b^2 = a^3 - 4*t^4*a := by exact_mod_cast E
        simp [← hb, quartic_y_zero t a b ht E']
      · have hne : I ≠ 0 := by
          intro hi
          simp [hi] at hI
        have hdiv : σ (y/I) = y/I := by simp [hanti.2, hsI]
        obtain ⟨b,hb⟩ := ratfixed (y/I) hdiv
        have hby : (b:K)*I = y := (eq_div_iff hne).mp hb
        rw [← ha, ← hby, mul_pow, hI] at E
        have E' : (b:K)^2 = (-(a:K))^3 - 4*(t:K)^4*(-(a:K)) := by linear_combination -E
        have Eb : b^2 = (-a)^3 - 4*t^4*(-a) := by exact_mod_cast E'
        simp [← hby, quartic_y_zero t (-a) b ht Eb]
    rw [two_nsmul]
    exact Point.add_self_of_Y_eq (by
      simp [negY, quarticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, hy])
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
  apply QuadraticAlgebra.ext <;> norm_num [gaussianI, pow_two,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
private theorem conj_gaussianI : gaussianConj gaussianI = -gaussianI := by
  change star gaussianI = -gaussianI
  ext <;> simp [gaussianI]

/-- The trace and the difference with its conjugate are both killed by two. -/
theorem gaussian_four (t : ℚ) (ht : t ≠ 0)
    (P : ((quarticCurve t).baseChange GaussianQ).toAffine.Point) : (4 : ℕ) • P = 0 := by
  classical
  let f := WeierstrassCurve.Affine.Point.map (W' := (quarticCurve t).toAffine) gaussianConj.toAlgHom
  have hf : f (f P) = P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [f, WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨star_star x, star_star y⟩
  have two := fixed_or_anti_two gaussianConj gaussian_fixed gaussianI gaussianI_sq conj_gaussianI t ht
  have hp := two (P + f P) (Or.inl (by change f (P + f P) = _; rw [map_add, hf, add_comm]))
  have hm := two (P - f P) (Or.inr (by change f (P - f P) = _; rw [map_sub, hf, neg_sub]))
  calc
    (4 : ℕ) • P = (2 : ℕ) • (P + f P) + (2 : ℕ) • (P - f P) := by abel
    _ = 0 := by rw [hp, hm, add_zero]
private theorem rat_two_nonsquare (q : ℚ) : q * q ≠ 2 := by
  intro h
  exact Nat.prime_two.not_isSquare
    (Rat.isSquare_natCast_iff.mp (show IsSquare ((2 : ℕ) : ℚ) from ⟨q, h.symm⟩))

/-- The Gaussian rationals do not contain a square root of two. -/
theorem gaussian_two_nonsquare (u : GaussianQ) : u^2 ≠ 2 := by
  intro h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  rw [pow_two] at hr hi
  change u.re*u.re + (-1)*u.im*u.im = 2 at hr
  change u.re*u.im + u.im*u.re + 0*u.im*u.im = 0 at hi
  have hp : u.re*u.im = 0 := by linarith only [hi]
  obtain ha | hb := mul_eq_zero.mp hp
  · rw [ha] at hr
    nlinarith only [hr, sq_nonneg u.im]
  · rw [hb] at hr
    apply rat_two_nonsquare u.re
    linarith only [hr]

/-- Multiplication by i interchanges the two square-root questions. -/
theorem gaussian_neg_two_nonsquare (u : GaussianQ) : u^2 ≠ -2 := by
  intro h
  apply gaussian_two_nonsquare (u * gaussianI)
  rw [mul_pow, h, gaussianI_sq]
  norm_num
open WeierstrassCurve.Affine

/-- If a point of the congruent-number-two curve is a double, its first
coordinate and its translate by the leftmost root are both squares. -/
theorem double_x_squares (t : ℚ)
    {P : ((quarticCurve t).baseChange GaussianQ).toAffine.Point} {x y : GaussianQ}
    {h : ((quarticCurve t).baseChange GaussianQ).toAffine.Nonsingular x y}
    (hd : (2 : ℕ) • P = .some x y h) : IsSquare x ∧ IsSquare (x + 2 * (t : GaussianQ)^2) := by
  let E := ((quarticCurve t).baseChange GaussianQ).toAffine
  cases P with
  | zero =>
    change (2 : ℕ) • (0 : E.Point) = _ at hd
    rw [two_nsmul, zero_add] at hd
    exact (Point.some_ne_zero h hd.symm).elim
  | some u v hP =>
    rw [two_nsmul] at hd
    by_cases hv : v = E.negY u v
    · rw [Point.add_self_of_Y_eq hv] at hd
      exact (Point.some_ne_zero h hd.symm).elim
    rw [Point.add_of_Y_ne hv] at hd
    have hX := (Point.some.inj hd).1
    change E.addX u u (E.slope u u v v) = x at hX
    rw [E.slope_of_Y_ne rfl hv] at hX
    have hv0 : v ≠ 0 := by
      intro hz
      apply hv
      simp [E, negY, quarticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, hz]
    have hEq : v^2 = u^3 - 4*(t:GaussianQ)^4*u := by
      simpa [quarticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, sub_eq_add_neg]
        using (equation_iff _ _).mp hP.1
    have hdbl : x = ((3*u^2 - 4*(t:GaussianQ)^4)/(2*v))^2 - u - u := by
      simpa [E, addX, negY, quarticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        sub_eq_add_neg, two_mul] using hX.symm
    have hv2 : 2*v ≠ 0 := mul_ne_zero (by norm_num) hv0
    have hcleared :
        x * (2*v)^2 = (3*u^2 - 4*(t:GaussianQ)^4)^2 - (u+u) * (2*v)^2 := by
      rw [hdbl, div_pow, sub_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hv2)]
      ring
    constructor
    · refine ⟨(u^2 + 4*(t:GaussianQ)^4)/(2*v), ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero _ hv2)]
      linear_combination hcleared - 8*u*hEq
    · refine ⟨((u+2*(t:GaussianQ)^2)^2-8*(t:GaussianQ)^4)/(2*v), ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero _ hv2)]
      linear_combination hcleared + (8*(t:GaussianQ)^2-8*u)*hEq
private theorem nonsquare_scaled (t : ℚ) (ht : t ≠ 0) {b : GaussianQ}
    (hn : ∀ u : GaussianQ, u^2 ≠ b) : ¬ IsSquare (b * (t : GaussianQ)^2) := by
  rintro ⟨v,hv⟩
  apply hn (v/(t:GaussianQ))
  have ht' : (t : GaussianQ) ≠ 0 := by exact_mod_cast ht
  rw [div_pow, div_eq_iff (pow_ne_zero _ ht')]
  rw [hv, pow_two]

/-- Adjoining i does not introduce a point of order four on this rational model. -/
theorem gaussian_two (t : ℚ) (ht : t ≠ 0)
    (P : ((quarticCurve t).baseChange GaussianQ).toAffine.Point) : (2 : ℕ) • P = 0 := by
  classical
  generalize hd : (2 : ℕ) • P = D
  cases D with
  | zero => rfl
  | some x y h =>
    exfalso
    have h4 := gaussian_four t ht P
    have hD : (2 : ℕ) • ((2 : ℕ) • P) = 0 := by
      rw [smul_smul]
      exact h4
    rw [hd, two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq] at hD
    have hy' := hD.2
    have hy : y = 0 := by
      have e : y = -y := by simpa [WeierstrassCurve.Affine.negY, quarticCurve,
        WeierstrassCurve.baseChange, WeierstrassCurve.map] using hy'
      linear_combination e/2
    have hxy := (WeierstrassCurve.Affine.equation_iff _ _).mp h.1
    have heq : y^2 = x^3 - 4*(t:GaussianQ)^4*x := by
      simpa [quarticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, sub_eq_add_neg] using hxy
    have prod0 : x * (x - 2*(t:GaussianQ)^2) * (x + 2*(t:GaussianQ)^2) = 0 := by
      rw [hy] at heq
      linear_combination -heq
    obtain ⟨s₀,s₁⟩ := double_x_squares t hd
    have hn := nonsquare_scaled t ht gaussian_two_nonsquare
    have hm := nonsquare_scaled t ht gaussian_neg_two_nonsquare
    rcases mul_eq_zero.mp prod0 with h₁|h₁
    · rcases mul_eq_zero.mp h₁ with hx|hx
      · exact hn (by simpa [hx] using s₁)
      · exact hn (sub_eq_zero.mp hx ▸ s₀)
    · have hx : x = (-2)*(t:GaussianQ)^2 := by linear_combination h₁
      exact hm (hx ▸ s₀)
private theorem rank_zero_of_killed {A : Type*} [AddCommGroup A] (N : ℕ)
    (hN : N ≠ 0) (h : ∀ a : A, N • a = 0) : Module.finrank ℤ A = 0 := by
  apply Module.finrank_eq_zero_of_not_faithfulSMul
  intro hf
  let _ := hf
  have hz : (N : ℤ) = 0 := eq_of_smul_eq_smul (α := A) (fun a => by simpa using h a)
  exact hN (by exact_mod_cast hz)

theorem gaussian_rank_zero (t : ℚ) (ht : t ≠ 0) :
    Module.finrank ℤ ((quarticCurve t).baseChange GaussianQ).toAffine.Point = 0 :=
  rank_zero_of_killed 4 (by decide) (gaussian_four t ht)

open WeierstrassCurve.Affine

theorem quartic_rank_zero (t : ℚ) (ht : t ≠ 0) :
    Module.finrank ℤ (quarticCurve t).toAffine.Point = 0 := by
  apply rank_zero_of_killed 2 (by decide)
  rintro (_ | ⟨x,y,h⟩)
  · exact nsmul_zero _
  · have hy := quartic_y_zero t x y ht (by simpa [equation_iff, quarticCurve, sub_eq_add_neg] using h.1)
    subst y
    rw [two_nsmul]
    apply Point.add_self_of_Y_eq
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
      simp only [Point.some.injEq]
      refine ⟨hx.trans hu.symm,?_⟩
      have hb : (y=36*t^3) ↔ (v=36*t^3) := by simpa [tag] using he
      have hne : -(36*t^3) ≠ 36*t^3 := by
        intro he
        have h : 36 * t^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
        apply h
        linarith
      rcases hy with hy|hy <;> rcases hv with hv|hv
      · exact hy.trans hv.symm
      · exact (hne (hv.symm.trans (hb.mp hy))).elim
      · exact (hne (hy.symm.trans (hb.mpr hv))).elim
      · exact hy.trans hv.symm
  let _ : Finite (cubicCurve t).toAffine.Point := Finite.of_injective tag inj
  exact rank_zero_of_killed _ Nat.card_pos.ne' (fun _ => card_nsmul_eq_zero')

private theorem bound_if_simple_pole_or_better {A : Type*} [AddCommGroup A]
    (hr : Module.finrank ℤ A = 0) {L : ℂ → ℂ} {a : ℤ}
    (ha : meromorphicOrderAt L 1 = a) (hL : (-1 : WithTop ℤ) ≤ meromorphicOrderAt L 1) :
    (Module.finrank ℤ A : ℤ) ≤ a + 1 := by
  rw [ha] at hL
  have hb : (-1 : ℤ) ≤ a := WithTop.coe_le_coe.mp hL
  rw [hr]
  omega

/-- A locally analytic continuation satisfies the order hypothesis at 1. -/
theorem simple_pole_bound_of_analytic {L : ℂ → ℂ} (hL : AnalyticAt ℂ L 1) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt L 1 :=
  (by decide : (-1 : WithTop ℤ) ≤ 0).trans hL.meromorphicOrderAt_nonneg
/-- The conclusion of the leased H3 at a single curve for continuations with
at worst a simple pole at 1. Holomorphy near 1 suffices by the preceding lemma. -/
def SimplePoleCase {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) : Prop :=
  ∀ (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (Module.finrank ℤ E.toAffine.Point : ℤ) ≤ a + 1

private theorem case_of_rank_zero {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) (h : Module.finrank ℤ E.toAffine.Point = 0) : SimplePoleCase E :=
  fun _ _ hL _ ha => bound_if_simple_pole_or_better h ha hL

/-- All the displayed models are nonsingular when t is nonzero. -/
theorem quartic_elliptic (t : ℚ) (ht : t ≠ 0) : (quarticCurve t).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  have h : (quarticCurve t).Δ = 4096*t^12 := by
    simp [quarticCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [h]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)

theorem cubic_elliptic (t : ℚ) (ht : t ≠ 0) : (cubicCurve t).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  have h : (cubicCurve t).Δ = -80621568*t^12 := by
    simp [cubicCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [h]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)

theorem h3_on_these_models (t : ℚ) (ht : t ≠ 0) :
    SimplePoleCase (quarticCurve t) ∧ SimplePoleCase (cubicCurve t) ∧
      SimplePoleCase ((quarticCurve t).baseChange GaussianQ) :=
  ⟨case_of_rank_zero _ (quartic_rank_zero t ht), case_of_rank_zero _ (cubic_rank_zero t ht),
    case_of_rank_zero _ (gaussian_rank_zero t ht)⟩

/-- The Gaussian affine coordinates of the congruent-number-two model. -/
theorem gaussian_coordinates (t : ℚ) (ht : t ≠ 0) (x y : GaussianQ) :
    y^2 = x^3 - 4*(t:GaussianQ)^4*x ↔
      y=0 ∧ (x=0 ∨ x=2*(t:GaussianQ)^2 ∨ x= -(2*(t:GaussianQ)^2)) := by
  let E := ((quarticCurve t).baseChange GaussianQ).toAffine
  let _ : (quarticCurve t).IsElliptic := quartic_elliptic t ht
  let _ : E.IsElliptic := show ((quarticCurve t).map (algebraMap ℚ GaussianQ)).IsElliptic from inferInstance
  constructor
  · intro he
    have heq : E.Equation x y := by
      apply (WeierstrassCurve.Affine.equation_iff _ _).mpr
      simpa [E, quarticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, sub_eq_add_neg] using he
    have hn := E.equation_iff_nonsingular.mp heq
    have hd := gaussian_two t ht (.some x y hn)
    rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq] at hd
    have e : y = -y := by
      simpa [WeierstrassCurve.Affine.negY, E, quarticCurve,
        WeierstrassCurve.baseChange, WeierstrassCurve.map] using hd.2
    have hy : y = 0 := by linear_combination e/2
    refine ⟨hy,?_⟩
    have hz : x * (x-2*(t:GaussianQ)^2) * (x+2*(t:GaussianQ)^2) = 0 := by
      rw [hy] at he
      linear_combination -he
    rcases mul_eq_zero.mp hz with h|h
    · rcases mul_eq_zero.mp h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (by linear_combination h))
  · rintro ⟨rfl,h|h|h⟩ <;> rw [h] <;> ring

#print axioms gaussian_four
#print axioms gaussian_two
#print axioms quartic_rank_zero
#print axioms cubic_rank_zero
#print axioms gaussian_rank_zero
#print axioms quartic_elliptic
#print axioms cubic_elliptic
#print axioms simple_pole_bound_of_analytic
#print axioms h3_on_these_models
#print axioms gaussian_coordinates
end BSDLowRank
