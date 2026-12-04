import Mathlib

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
