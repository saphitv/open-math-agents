import Mathlib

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
