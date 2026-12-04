import Mathlib

/-! A D4 analogue of the Gram determinant identity in MathOverflow 325830,
and an exact test of the E8 formula at zero angles with the trivial character. -/


namespace GramRoot

abbrev D4Vector := Fin 4 → ℤ

/-- The six possible supports, with coefficients in coordinate order. -/
def d4Supports (a b : ℤ) : List D4Vector :=
  [![a, b, 0, 0], ![a, 0, b, 0], ![a, 0, 0, b],
   ![0, a, b, 0], ![0, a, 0, b], ![0, 0, a, b]]

/-- The standard roots ±eᵢ ±eⱼ of D₄, each taken once. -/
def d4Roots : List D4Vector :=
  d4Supports 1 1 ++ d4Supports 1 (-1) ++ d4Supports (-1) 1 ++ d4Supports (-1) (-1)

def d4f1 : D4Vector := ![1, 1, 0, 0]
def d4f2 : D4Vector := ![1, -1, 0, 0]
def d4f3 : D4Vector := ![0, 0, 1, 1]
def d4f4 : D4Vector := ![0, 0, 1, -1]

theorem d4Roots_length : d4Roots.length = 24 := rfl

theorem d4Roots_nodup : d4Roots.Nodup := by decide

noncomputable def d4Character (z₁ z₂ z₃ : ℂ) (r : D4Vector) : ℂ :=
  z₁ ^ (r ⬝ᵥ d4f1) * z₂ ^ (r ⬝ᵥ d4f2) * z₃ ^ (r ⬝ᵥ d4f3)

def d4OuterRoots := d4Roots.filter fun r => |r ⬝ᵥ d4f4| ≠ 1
def d4MiddleRoots := d4Roots.filter fun r => |r ⬝ᵥ d4f4| = 1

theorem d4OuterRoots_length : d4OuterRoots.length = 8 := by decide
theorem d4MiddleRoots_length : d4MiddleRoots.length = 16 := by decide

noncomputable def d4Coordinate (z : ℂ) : ℂ := (z + 1 / z) / 2

private theorem d4Character_vec (x y z : ℂ) (a b c d : ℤ) :
    d4Character x y z ![a, b, c, d] = x ^ (a + b) * y ^ (a - b) * z ^ (c + d) := by
  simp [d4Character, d4f1, d4f2, d4f3, dotProduct, Fin.sum_univ_four, sub_eq_add_neg]

set_option maxRecDepth 4096 in
theorem d4OuterRoots_sum (x y z : ℂ) :
    (d4OuterRoots.map (d4Character x y z)).sum =
      x ^ 2 + (x ^ 2)⁻¹ + y ^ 2 + (y ^ 2)⁻¹ + z ^ 2 + (z ^ 2)⁻¹ + 2 := by
  norm_num [d4OuterRoots, d4Roots, d4Supports, d4f4, d4Character_vec,
    zpow_neg, List.filter_cons, List.sum_cons]
  ring

set_option maxRecDepth 4096 in
theorem d4MiddleRoots_sum (x y z : ℂ) :
    (d4MiddleRoots.map (d4Character x y z)).sum =
      2 * (x + x⁻¹) * (y + y⁻¹) * (z + z⁻¹) := by
  norm_num [d4MiddleRoots, d4Roots, d4Supports, d4f4, d4Character_vec,
    zpow_neg, List.filter_cons, List.sum_cons]
  ring

/-- The determinant in normalized character coordinates is the weighted D₄ root sum. -/
theorem d4_character_identity (x y z : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    1 - d4Coordinate x ^ 2 - d4Coordinate y ^ 2 - d4Coordinate z ^ 2 -
      2 * d4Coordinate x * d4Coordinate y * d4Coordinate z =
    -(1 / 4 : ℂ) * (d4OuterRoots.map (d4Character x y z)).sum -
      (1 / 8 : ℂ) * (d4MiddleRoots.map (d4Character x y z)).sum := by
  rw [d4OuterRoots_sum, d4MiddleRoots_sum]
  unfold d4Coordinate
  field_simp
  ring

end GramRoot


namespace GramRoot

/-- Integer coordinates for twice a root in the standard Euclidean model of E₈. -/
abbrev E8Double := Fin 8 → ℤ

/-- All permutations of (±1, ±1, 0, 0, 0, 0, 0, 0), in doubled coordinates. -/
def e8IntegralRoots : List E8Double := do
  let i ← List.finRange 8
  let j ← List.finRange 8
  guard (i < j)
  let a ← ([2, -2] : List ℤ)
  let b ← ([2, -2] : List ℤ)
  return fun k => if k = i then a else if k = j then b else 0

/-- The set bits give the positions of the minus signs in a half-integral root. -/
def e8HalfRoots : List E8Double := do
  let mask ← List.range 256
  guard (((List.range 8).countP mask.testBit) % 2 = 0)
  return fun k => if mask.testBit k.val then -1 else 1

def e8Roots : List E8Double := e8IntegralRoots ++ e8HalfRoots

/-- Pairing with e₆ + e₇ (zero-based indices), after undoing the doubling. -/
def e8Pair7 (v : E8Double) : ℤ := (v 6 + v 7) / 2

/-- Pairing with e₆ - e₇ (zero-based indices), after undoing the doubling. -/
def e8Pair8 (v : E8Double) : ℤ := (v 6 - v 7) / 2

set_option maxRecDepth 10000 in
theorem e8_root_counts :
    e8IntegralRoots.length = 112 ∧ e8HalfRoots.length = 128 ∧ e8Roots.length = 240 := by
  decide +kernel

/-- Reading the doubled coordinates as base-five digits gives an integer label. -/
private def e8Label (v : E8Double) : ℤ :=
  (List.finRange 8).foldl (fun n i => 5 * n + (v i + 2)) 0

set_option maxRecDepth 10000 in
theorem e8_roots_nodup : e8Roots.Nodup := by
  apply List.Nodup.of_map e8Label
  decide +kernel

set_option maxRecDepth 10000 in
theorem e8_pairings_exact :
    e8Roots.all (fun v =>
      2 * e8Pair7 v == v 6 + v 7 && 2 * e8Pair8 v == v 6 - v 7) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem e8_fibre_counts :
    e8Roots.countP (fun v => e8Pair7 v == 0 && e8Pair8 v % 2 == 0) = 62 ∧
    e8Roots.countP (fun v => e8Pair7 v == 0 && e8Pair8 v % 2 == 1) = 64 ∧
    e8Roots.countP (fun v => e8Pair7 v != 0 && e8Pair8 v != 0) = 48 := by
  decide +kernel

end GramRoot


namespace GramRoot

def gram3 (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, -a, -b; -a, 1, -c; -b, -c, 1]

theorem gram3_det (a b c : ℂ) :
    (gram3 a b c).det = 1 - a^2 - b^2 - c^2 - 2*a*b*c := by
  simp [Matrix.det_fin_three, gram3]
  ring

def gram4Zero : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1,-1,-1,-1; -1,1,-1,-1; -1,-1,1,-1; -1,-1,-1,1]

theorem gram4_zero_det : gram4Zero.det = -16 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  decide +kernel

end GramRoot

namespace GramRoot

/-- The Gram determinant for a triangle is a sum of characters over two classes of D₄ roots. -/
theorem gram3_angle_identity (a b c : ℂ) :
    (gram3 (Complex.cos a) (Complex.cos b) (Complex.cos c)).det =
      let chi := d4Character (Complex.exp (a * Complex.I))
        (Complex.exp (b * Complex.I)) (Complex.exp (c * Complex.I));
      -(1/4 : ℂ) * (d4OuterRoots.map chi).sum - (1/8 : ℂ) * (d4MiddleRoots.map chi).sum := by
  have coord (u : ℂ) : d4Coordinate (Complex.exp (u * Complex.I)) = Complex.cos u := by
    simp [d4Coordinate, Complex.cos, neg_mul, Complex.exp_neg, one_div]
  rw [gram3_det, ← coord a, ← coord b, ← coord c]
  exact d4_character_identity _ _ _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- The numerical right hand side printed in the question for the trivial character. -/
def printedTrivial : ℚ :=
  -(1/8 : ℚ) * ((e8Roots.countP (fun r => e8Pair7 r == 0 && e8Pair8 r % 2 == 0) : ℕ) -
    (e8Roots.countP (fun r => e8Pair7 r == 0 && e8Pair8 r % 2 == 1) : ℚ)) +
    (1/16 : ℚ) * e8Roots.countP (fun r => e8Pair7 r != 0 && e8Pair8 r != 0) - 1

theorem zero_angle_comparison :
    gram4Zero.det = -16 ∧ printedTrivial = 9/4 ∧ gram4Zero.det ≠ printedTrivial := by
  obtain ⟨he, ho, hb⟩ := e8_fibre_counts
  norm_num [gram4_zero_det, printedTrivial, he, ho, hb]

end GramRoot

namespace GramRoot

/-- Adjoint torus character in type D₄: four zero weights and the 24 roots. -/
noncomputable def adjointD4 (x y z w : ℂ) : ℂ :=
  4 + (d4Roots.map fun r => d4Character x y z r * w ^ (r ⬝ᵥ d4f4)).sum

private theorem fourth_vec (a b c d : ℤ) :
    (![a,b,c,d] : D4Vector) ⬝ᵥ d4f4 = c - d := by
  simp [d4f4, dotProduct, Fin.sum_univ_four, sub_eq_add_neg]

private noncomputable def axisSum (x : ℂ) := x^2 + (x^2)⁻¹
private noncomputable def pairSum (x : ℂ) := x + x⁻¹

set_option maxRecDepth 4096 in
private theorem adjoint_expand (x y z w : ℂ) :
    adjointD4 x y z w = 4 + axisSum x + axisSum y + axisSum z + axisSum w +
      pairSum x * pairSum y * pairSum z * pairSum w := by
  norm_num [adjointD4, d4Roots, d4Supports, d4Character_vec, fourth_vec, d4f4, zpow_neg,
    axisSum, pairSum, List.sum_cons]
  ring

private theorem axis_as_square {x : ℂ} (h : x ≠ 0) :
    axisSum x = (pairSum x)^2 - 2 := by
  unfold axisSum pairSum
  field_simp
  ring

/-- At fourth torus trace 1, the triangle Gram determinant is (1 - χ_adj)/4. -/
theorem gram3_adjoint (x y z w : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hw : w ≠ 0) (ht : w + w⁻¹ = 1) :
    4 * (gram3 (d4Coordinate x) (d4Coordinate y) (d4Coordinate z)).det =
      1 - adjointD4 x y z w := by
  rw [gram3_det, adjoint_expand, axis_as_square hx, axis_as_square hy,
    axis_as_square hz, axis_as_square hw, show pairSum w = 1 from ht]
  simp only [pairSum, d4Coordinate, one_div]
  ring

end GramRoot


namespace GramRoot

theorem fourth_torus_trace :
    let w := Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)
    w ≠ 0 ∧ w + w⁻¹ = 1 := by
  dsimp only
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  have h : Complex.cos (((Real.pi / 3 : ℝ) : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_three]
    norm_num
  rw [Complex.cos, neg_mul, Complex.exp_neg] at h
  linear_combination 2 * h

end GramRoot

namespace GramRoot

/-- Every triangle Gram determinant is the indicated specialization of the D₄ adjoint character. -/
theorem triangle_adjoint (a b c : ℝ) :
    4 * (gram3 (Complex.cos a) (Complex.cos b) (Complex.cos c)).det =
      1 - adjointD4 (Complex.exp (a * Complex.I)) (Complex.exp (b * Complex.I))
        (Complex.exp (c * Complex.I)) (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) := by
  have coord (u : ℝ) : d4Coordinate (Complex.exp (u * Complex.I)) = Complex.cos u := by
    simp [d4Coordinate, Complex.cos, neg_mul, Complex.exp_neg, one_div]
  rw [← coord a, ← coord b, ← coord c]
  exact gram3_adjoint _ _ _ _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _) fourth_torus_trace.1 fourth_torus_trace.2

end GramRoot

#print axioms GramRoot.triangle_adjoint
#print axioms GramRoot.gram3_angle_identity
#print axioms GramRoot.zero_angle_comparison
#print axioms GramRoot.e8_roots_nodup
