import Mathlib

/-! A direct infinite-order proof for (0,0) on y²+y=x³+x²−2x, using 2-adic growth. -/
namespace MO55423.Explicit

abbrev E : WeierstrassCurve.Affine ℚ := ⟨0,1,1,-2,0⟩
open WeierstrassCurve.Affine

local notation "norm₂" => padicNorm 2

private theorem norm_pow (x : ℚ) (n : ℕ) : norm₂ (x^n) = norm₂ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,padicNorm.mul,ih]

private def num (x : ℚ) := x^4 + (4*x^2 + ((-2)*x + 3))
private def den (x : ℚ) := 4*x^3 + (4*x^2 + ((-8)*x + 1))

private theorem norm_num_den (x : ℚ) (hx : 4 ≤ norm₂ x) :
    norm₂ (num x) = norm₂ x ^ 4 ∧ norm₂ (den x) = (1/4)*norm₂ x ^ 3 := by
  let u := norm₂ x
  have hu : 4 ≤ u := hx
  have c2 : norm₂ (-2) = 1/2 := by decide +kernel
  have c3 : norm₂ 3 = 1 := by decide +kernel
  have c4 : norm₂ 4 = 1/4 := by decide +kernel
  have c8 : norm₂ (-8) = 1/8 := by decide +kernel
  have c1 : norm₂ 1 = 1 := by decide +kernel
  have n2 : 16 ≤ u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ u+4)]
  have n3 : 4*u^2 ≤ u^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg u)]
  have n4 : 4*u^3 ≤ u^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u^3 by positivity)]
  have small (a b ca cb : ℚ) (ha : norm₂ a = ca) (hb : norm₂ b = cb) :
      norm₂ (4*x^2 + (a*x+b)) ≤ (1/4)*u^2 + (ca*u + cb) := by
    calc
      _ ≤ norm₂ (4*x^2) + norm₂ (a*x+b) := padicNorm.triangle_ineq ..
      _ ≤ norm₂ (4*x^2) + (norm₂ (a*x) + norm₂ b) := by
        gcongr
        exact padicNorm.triangle_ineq ..
      _ = _ := by simp only [padicNorm.mul, norm_pow, ha,hb,c4,u]
  have aux : u ≤ u^2 := by nlinarith [mul_nonneg (show 0 ≤ u by linarith) (show 0 ≤ u-1 by linarith)]
  constructor
  · have h := small _ _ _ _ c2 c3
    have lt : norm₂ (4*x^2 + ((-2)*x + 3)) < norm₂ (x^4) := by
      rw [norm_pow]; change _ < u^4; linarith
    rw [num, padicNorm.add_eq_max_of_ne lt.ne', max_eq_left lt.le,norm_pow]
  · have h := small _ _ _ _ c8 c1
    have lt : norm₂ (4*x^2 + ((-8)*x + 1)) < norm₂ (4*x^3) := by
      rw [padicNorm.mul,c4,norm_pow]; change _ < (1/4)*u^3; linarith
    rw [den, padicNorm.add_eq_max_of_ne lt.ne', max_eq_left lt.le,padicNorm.mul,c4,norm_pow]

def size : E.Point → ℚ
  | .zero => 0
  | .some x _ _ => norm₂ x

theorem size_double (P : E.Point) (hP : 4 ≤ size P) : size (2 • P) = 4 * size P := by
  cases P with
  | zero => norm_num [size] at hP
  | some x y h =>
    change 4 ≤ norm₂ x at hP
    obtain ⟨hn,hd⟩ := norm_num_den x hP
    have eq : y^2+y=x^3+x^2-2*x := by
      simpa [WeierstrassCurve.Affine.equation_iff,E,sub_eq_add_neg] using h.1
    have ds : den x = (2*y+1)^2 := by unfold den; nlinarith
    have dn : den x ≠ 0 := by
      intro hz
      rw [hz] at hd
      simp only [padicNorm.zero] at hd
      have hu : 0 < norm₂ x := by linarith
      have : 0 < (1/4 : ℚ)*norm₂ x^3 := by positivity
      linarith
    have yne : 2*y+1 ≠ 0 := by intro hz; apply dn; rw [ds,hz]; norm_num
    have ny : y ≠ E.negY x y := by simp [WeierstrassCurve.Affine.negY]; intro hh; apply yne; linarith
    change size (2 • (Point.some x y h)) = 4 * norm₂ x
    rw [two_nsmul,Point.add_some (fun hh => ny hh.2)]
    change norm₂ (E.addX x x (E.slope x x y y)) = 4 * norm₂ x
    have formula : E.addX x x (E.slope x x y y) = num x / den x := by
      rw [E.slope_of_Y_ne rfl ny]
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, zero_mul,
        mul_one,add_zero,sub_zero]
      rw [show y-(-y-1) = 2*y+1 by ring]
      rw [ds]; unfold num
      field_simp [yne]
      linear_combination (-(8*x+4))*eq
    rw [formula,padicNorm.div,hn,hd]
    field_simp [(by linarith : norm₂ x ≠ 0)]

/-- One multiple in the 2-adic region of strict growth certifies infinite order. -/
theorem infinite_of_size_multiple (Q : E.Point) (k : ℕ) (base : 4 ≤ size (k • Q)) :
    ¬IsOfFinAddOrder Q := by
  let P := k • Q
  let a : ℕ → E.Point := fun n => (2^n : ℕ) • P
  have grow (n : ℕ) : 4 ≤ size (a n) ∧ size (a n) < size (a (n+1)) := by
    have step (k : ℕ) (hk : 4 ≤ size (a k)) : size (a (k+1)) = 4 * size (a k) := by
      have e : a (k+1) = (2:ℕ) • a k := by change (2^(k+1) : ℕ) • P = 2 • (2^k : ℕ) • P; rw [pow_succ',mul_nsmul]; exact smul_comm _ _ _
      rw [e]; exact size_double _ hk
    induction n with
    | zero =>
      have hz : 4 ≤ size (a 0) := by simpa [a,P] using base
      exact ⟨hz, by rw [step 0 hz]; linarith⟩
    | succ n ih =>
      have hle := ih.1.trans ih.2.le
      exact ⟨hle, by rw [step _ hle]; linarith⟩
  have inc : StrictMono (fun n => size (a n)) := strictMono_nat_of_lt_succ fun n => (grow n).2
  intro hf
  have hP : IsOfFinAddOrder P := hf.nsmul
  have := hP.finite_multiples.to_subtype
  let g (n : ℕ) : AddSubmonoid.multiples P := ⟨a n,⟨2^n,rfl⟩⟩
  apply not_injective_infinite_finite g
  exact fun _ _ h => inc.injective (congrArg (fun q : AddSubmonoid.multiples P => size q.val) h)

def originPoint : E.Point :=
  .some 0 0 (by norm_num [WeierstrassCurve.Affine.nonsingular_iff',WeierstrassCurve.Affine.equation_iff,E])

def selectedPoint : E.Point :=
  .some (-1) 1 (by norm_num [WeierstrassCurve.Affine.nonsingular_iff',WeierstrassCurve.Affine.equation_iff,E])

/-- The 2-adic test certifies both candidate points without a rational torsion theorem. -/
theorem sample_infinite_order : ¬IsOfFinAddOrder originPoint ∧ ¬IsOfFinAddOrder selectedPoint :=
  ⟨infinite_of_size_multiple _ 5 (by decide +kernel), infinite_of_size_multiple _ 5 (by decide +kernel)⟩

end MO55423.Explicit
#print axioms MO55423.Explicit.sample_infinite_order
