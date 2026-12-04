import OMAStatements.S_mo_316985
namespace SymmetricUnitaryWeights.Three

open OMA.S_mo_316985 Matrix
open scoped BigOperators ComplexConjugate

-- Girard et al., "On the mixed-unitary rank of quantum channels", Theorem 23.
noncomputable def alpha : ℂ := ⟨3/8, Real.sqrt 15 / 8⟩
noncomputable def omega3 : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩
noncomputable def family : Fin 6 → SquareMatrix 3 :=
  ![!![1,0,0; 0,omega3,0; 0,0,conj omega3],
    !![1,0,0; 0,conj omega3,0; 0,0,omega3],
    !![1/2,-alpha,-alpha; -alpha,1/2,-alpha; -alpha,-alpha,1/2],
    !![1/2,alpha,-alpha; alpha,1/2,alpha; -alpha,alpha,1/2],
    !![1/2,alpha,alpha; alpha,1/2,-alpha; alpha,-alpha,1/2],
    !![1/2,-alpha,alpha; -alpha,1/2,alpha; alpha,alpha,1/2]]

local macro "coordinates" : tactic =>
  `(tactic| (apply Complex.ext <;>
    norm_num [family, alpha, omega3, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im] <;>
    ring_nf <;> norm_num [Real.sq_sqrt]))


example : Matrix.trace (family 0 * (family 1).conjTranspose) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  coordinates
example : Matrix.trace (family 2 * (family 3).conjTranspose) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  coordinates
end SymmetricUnitaryWeights.Three
