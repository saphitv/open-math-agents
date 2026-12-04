import Mathlib

open Polynomial MeasureTheory

namespace OMA.S_mo_326000

/-- Integration by parts for the weighted energy of a polynomial solution of the ODE. -/
theorem ode_weighted_integral (p w : ℝ[X]) (a b d l : ℝ)
    (hwa : w.eval a = 0) (hwb : w.eval b = 0)
    (hw'a : w.derivative.eval a = 0) (hw'b : w.derivative.eval b = 0)
    (hode : ∀ x : ℝ, (1 - x ^ 2) * p.derivative.derivative.eval x -
      d * x * p.derivative.eval x + l * p.eval x = 0) (hl : 0 < l) :
    (∫ x in a..b, w.eval x * ((p.eval x) ^ 2 + (1 - x ^ 2) * (p.derivative.eval x) ^ 2 / l)) =
      ∫ x in a..b, (2 * w.eval x +
        (((w * (1 - X ^ 2)).derivative + C d * X * w).derivative.eval x) / (2 * l)) *
        (p.eval x) ^ 2 := by
  let A : ℝ[X] := w * (1 - X ^ 2)
  let B : ℝ[X] := A.derivative + C d * X * w
  let F := fun x : ℝ =>
    (A.eval x * p.eval x * p.derivative.eval x - B.eval x * (p.eval x) ^ 2 / 2) / l
  let L := fun x : ℝ =>
    w.eval x * ((p.eval x) ^ 2 + (1 - x ^ 2) * (p.derivative.eval x) ^ 2 / l)
  let R := fun x : ℝ =>
    (2 * w.eval x + B.derivative.eval x / (2 * l)) * (p.eval x) ^ 2
  change (∫ x in a..b, L x) = ∫ x in a..b, R x
  have hL : Continuous L := by
    dsimp [L]
    fun_prop
  have hR : Continuous R := by
    dsimp [R]
    fun_prop
  have hF (x : ℝ) : HasDerivAt F (L x - R x) x := by
    have h := ((((A.hasDerivAt x).mul (p.hasDerivAt x)).mul
      (p.derivative.hasDerivAt x)).sub
      (((B.hasDerivAt x).mul ((p.hasDerivAt x).pow 2)).div_const 2) |>.div_const l)
    apply h.congr_deriv
    simp only [L, R, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    simp only [show A.eval x = w.eval x * (1 - x ^ 2) by simp [A],
      show B.eval x = A.derivative.eval x + d * x * w.eval x by simp [B]]
    field_simp [hl.ne']
    linear_combination 2 * w.eval x * p.eval x * hode x
  have hzero (x : ℝ) (hw : w.eval x = 0) (hw' : w.derivative.eval x = 0) : F x = 0 := by
    simp [F, B, A, derivative_mul, hw, hw']
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := fun x => L x - R x) (a := a) (b := b)
    (fun x _ => hF x) ((hL.sub hR).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (hL.intervalIntegrable a b) (hR.intervalIntegrable a b),
    hzero b hwb hw'b, hzero a hwa hw'a, sub_self] at hi
  exact sub_eq_zero.mp hi

end OMA.S_mo_326000
