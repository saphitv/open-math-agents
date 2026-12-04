import Mathlib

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
