import Mathlib

/-!
Explicit integer-independence certificate on the rational elliptic curve
of conductor 5077. The points are from Buhler, Gross and Zagier (1985),
section 2, https://doi.org/10.2307/2007967. This proves the algebraic
conclusion in the odd-order BSD problem for this curve and a = 3.
-/

namespace BSD5077
open WeierstrassCurve.Affine

abbrev E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 1, -7, 6⟩

theorem disc : E.Δ = 5077 := by
  norm_num [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : E.IsElliptic := ⟨by rw [disc]; norm_num⟩

local macro "point_ok" : tactic =>
  `(tactic| norm_num [nonsingular_iff', equation_iff, E])

def P₀ : E.Point := .some 0 2 (by point_ok)
def P₁ : E.Point := .some 1 0 (by point_ok)
def P₂ : E.Point := .some 2 0 (by point_ok)
private def S₀₁ : E.Point := .some 3 3 (by point_ok)
private def S₀₂ : E.Point := .some (-1) (-4) (by point_ok)
private def S₁₂ : E.Point := .some (-3) (-1) (by point_ok)
private def S₀₁₂ : E.Point := .some 4 (-7) (by point_ok)

local macro "point_sum" : tactic =>
  `(tactic| (rw [Point.add_of_X_ne (by norm_num), Point.some.injEq]
             norm_num [WeierstrassCurve.Affine.slope, addX, addY, negY, negAddY, E]))

private theorem sum01 : P₀ + P₁ = S₀₁ := by
  unfold P₀ P₁ S₀₁
  point_sum

private theorem sum02 : P₀ + P₂ = S₀₂ := by
  unfold P₀ P₂ S₀₂
  point_sum

private theorem sum12 : P₁ + P₂ = S₁₂ := by
  unfold P₁ P₂ S₁₂
  point_sum

private theorem sum012 : P₀ + P₁ + P₂ = S₀₁₂ := by
  rw [sum01]
  unfold S₀₁ P₂ S₀₁₂
  point_sum

end BSD5077

namespace BSD5077


open WeierstrassCurve.Affine

private theorem doubling_denominator {x y : ℚ} (h : E.Nonsingular x y) :
    4*x^3 - 28*x + 25 = (2*y + 1)^2 := by
  have eq : y^2 + y = x^3 - 7*x + 6 := by
    simpa [WeierstrassCurve.Affine.equation_iff, E, sub_eq_add_neg] using h.1
  nlinarith

/-- The x-coordinate of an affine double satisfies the duplication quartic. -/
theorem quartic_of_double (Q : E.Point) {t w : ℚ} {h : E.Nonsingular t w}
    (hd : (2 : ℕ) • Q = Point.some t w h) :
    ∃ x : ℚ, x^4 + 14*x^2 - 50*x + 49 = t * (4*x^3 - 28*x + 25) := by
  cases Q with
  | zero =>
    change (2 : ℕ) • (0 : E.Point) = _ at hd
    rw [two_nsmul, zero_add] at hd
    exact (Point.some_ne_zero h hd.symm).elim
  | some x y hy =>
    rw [two_nsmul] at hd
    by_cases hv : y = E.negY x y
    · rw [Point.add_self_of_Y_eq hv] at hd
      exact (Point.some_ne_zero h hd.symm).elim
    · rw [Point.add_of_Y_ne hv] at hd
      have ht := (Point.some.inj hd).1
      change E.addX x x (E.slope x x y y) = t at ht
      have hz : 2*y + 1 ≠ 0 := by
        intro he
        apply hv
        simp [WeierstrassCurve.Affine.negY]
        linarith
      rw [E.slope_of_Y_ne rfl hv] at ht
      simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY] at ht
      rw [show y - (-y - 1) = 2*y + 1 by ring] at ht
      field_simp [hz] at ht
      have hden := doubling_denominator hy
      refine ⟨x, ?_⟩
      linear_combination ht + (t + 2*x) * hden.symm

/-- If the cubic has no rational root, doubling has trivial kernel. -/
theorem two_zsmul_eq_zero_imp
    (hden : ∀ x : ℚ, 4*x^3 - 28*x + 25 ≠ 0) (Q : E.Point)
    (hQ : (2 : ℤ) • Q = 0) : Q = 0 := by
  cases Q with
  | zero => rfl
  | some x y h =>
    have hv : y ≠ E.negY x y := by
      intro he
      simp [WeierstrassCurve.Affine.negY] at he
      apply hden x
      rw [doubling_denominator h, show 2*y + 1 = 0 by linarith]
      norm_num
    rw [two_zsmul, Point.add_of_Y_ne hv] at hQ
    exact (Point.some_ne_zero _ hQ).elim

end BSD5077

namespace BSD5077

open Polynomial

/-- The denominator in the duplication formula has no rational zero. -/
theorem duplicationDenominator_ne_zero (x : ℚ) : 4*x^3 - 28*x + 25 ≠ 0 := by
  intro hx
  let p : ℤ[X] := X^3 - 112*X + 400
  have hp : p.Monic := by dsimp [p]; monicity!
  have he : (4*x)^3 - 112*(4*x) + 400 = 0 := by linarith only [hx]
  have hr : aeval (4*x) p = 0 := by simpa [p, map_ofNat] using he
  obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic hp hr
  change (z : ℚ) = 4*x at hz
  rw [← hz] at he
  have hi : z^3 - 112*z + 400 = 0 := by exact_mod_cast he
  have hm : (z : ZMod 3)^3 - 112*(z : ZMod 3) + 400 = 0 := by
    simpa using congrArg (Int.castRingHom (ZMod 3)) hi
  exact (by decide : ∀ y : ZMod 3, y^3 - 112*y + 400 ≠ 0) z hm

/-- The seven indicated integers cannot be the x-coordinate of a rational double. -/
theorem duplicationQuartic_ne (t : ℤ) (ht : t ∈ ({0, 1, 2, 3, -1, -3, 4} : Finset ℤ))
    (x : ℚ) : x^4 + 14*x^2 - 50*x + 49 ≠ (t : ℚ)*(4*x^3 - 28*x + 25) := by
  intro hx
  let p : ℤ[X] := X^4 + 14*X^2 - 50*X + 49 - C t*(4*X^3 - 28*X + 25)
  have hp : p.Monic := by dsimp [p]; monicity!
  have hr : aeval x p = 0 := by simp [p, map_ofNat, hx]
  obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic hp hr
  change (z : ℚ) = x at hz
  subst x
  have hi : z^4 + 14*z^2 - 50*z + 49 = t*(4*z^3 - 28*z + 25) := by exact_mod_cast hx
  have obstruct (n : ℕ) (h : ∀ y : ZMod n,
      y^4 + 14*y^2 - 50*y + 49 ≠ (t : ZMod n)*(4*y^3 - 28*y + 25)) : False := by
    apply h z
    simpa using congrArg (Int.castRingHom (ZMod n)) hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact obstruct 5 (by decide) | exact obstruct 7 (by decide)

end BSD5077

namespace BSD5077

variable {G : Type*} [AddCommGroup G]

/-- A relation whose coefficients must all be even can be repeatedly divided by two. -/
private theorem zero_of_even_relations (A B C : G)
    (ht : ∀ Q : G, (2 : ℤ) • Q = 0 → Q = 0)
    (heven : ∀ a b c : ℤ, a • A + b • B + c • C = 0 → 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c)
    (a b c : ℤ) (h : a • A + b • B + c • C = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  induction hsize : a.natAbs + b.natAbs + c.natAbs using Nat.strong_induction_on
      generalizing a b c with
  | h n ih =>
    by_cases hz : a = 0 ∧ b = 0 ∧ c = 0
    · exact hz
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩ := heven a b c h
    have hhalf : i • A + j • B + k • C = 0 := by
      apply ht
      simpa only [smul_add, mul_smul] using h
    have hlt : i.natAbs + j.natAbs + k.natAbs < n := by
      rw [← hsize]
      simp only [Int.natAbs_mul]
      change _ < 2 * _ + 2 * _ + 2 * _
      have hn : ¬(i.natAbs = 0 ∧ j.natAbs = 0 ∧ k.natAbs = 0) := by
        simpa using hz
      omega
    obtain ⟨hi, hj, hk⟩ := ih _ hlt i j k hhalf rfl
    simp [hi, hj, hk]

/-- With trivial 2-torsion, independence modulo doubling implies integer independence. -/
theorem independent_of_parity (A B C : G)
    (ht : ∀ Q : G, (2 : ℤ) • Q = 0 → Q = 0)
    (hA : ∀ Q : G, (2 : ℕ) • Q ≠ A)
    (hB : ∀ Q : G, (2 : ℕ) • Q ≠ B)
    (hC : ∀ Q : G, (2 : ℕ) • Q ≠ C)
    (hAB : ∀ Q : G, (2 : ℕ) • Q ≠ A + B)
    (hAC : ∀ Q : G, (2 : ℕ) • Q ≠ A + C)
    (hBC : ∀ Q : G, (2 : ℕ) • Q ≠ B + C)
    (hABC : ∀ Q : G, (2 : ℕ) • Q ≠ A + B + C) :
    LinearIndependent ℤ ![A, B, C] := by
  have heven (a b c : ℤ) (h : a • A + b • B + c • C = 0) :
      2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
    have split (t : ℤ) (P : G) :
        t • P = (2 : ℤ) • ((t / 2) • P) + (t % 2) • P := by
      rw [← mul_smul, ← add_smul]
      congr 1
      omega
    have key : (2 : ℕ) • (-((a / 2) • A + (b / 2) • B + (c / 2) • C)) =
        (a % 2) • A + (b % 2) • B + (c % 2) • C := by
      apply eq_of_sub_eq_zero
      calc
        _ = -(a • A + b • B + c • C) := by
          rw [split a A, split b B, split c C, two_nsmul]
          simp only [two_zsmul]
          abel
        _ = 0 := by simp [h]
    have bit (t : ℤ) : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases bit a with ha | ha <;> rcases bit b with hb | hb <;> rcases bit c with hc | hc
    all_goals simp only [ha, hb, hc, zero_smul, one_smul, zero_add, add_zero] at key
    all_goals first | omega | exact (hA _ key).elim | exact (hB _ key).elim |
      exact (hC _ key).elim | exact (hAB _ key).elim | exact (hAC _ key).elim |
      exact (hBC _ key).elim | exact (hABC _ key).elim
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have h : g 0 • A + g 1 • B + g 2 • C = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hg
  obtain ⟨ha, hb, hc⟩ := zero_of_even_relations A B C ht heven _ _ _ h
  fin_cases i <;> assumption

end BSD5077

namespace BSD5077

open WeierstrassCurve.Affine

private theorem not_double_at (t : ℤ)
    (ht : t ∈ ({0, 1, 2, 3, -1, -3, 4} : Finset ℤ))
    {w : ℚ} {h : E.Nonsingular t w} (Q : E.Point) :
    (2 : ℕ) • Q ≠ Point.some (t : ℚ) w h := by
  intro hd
  obtain ⟨x, hx⟩ := quartic_of_double Q hd
  exact duplicationQuartic_ne t ht x hx

/-- On y² + y = x³ - 7x + 6, the rational points (0,2), (1,0) and
(2,0) admit no nonzero integral relation. -/
theorem independent : LinearIndependent ℤ ![P₀, P₁, P₂] := by
  apply independent_of_parity P₀ P₁ P₂ (two_zsmul_eq_zero_imp duplicationDenominator_ne_zero)
  · exact not_double_at 0 (by decide)
  · exact not_double_at 1 (by decide)
  · exact not_double_at 2 (by decide)
  · rw [sum01]
    exact not_double_at 3 (by decide)
  · rw [sum02]
    exact not_double_at (-1) (by decide)
  · rw [sum12]
    exact not_double_at (-3) (by decide)
  · rw [sum012]
    exact not_double_at 4 (by decide)

theorem three_independent_points : ∃ v : Fin 3 → E.Point, LinearIndependent ℤ v :=
  ⟨![P₀, P₁, P₂], independent⟩

end BSD5077

#print axioms BSD5077.three_independent_points
