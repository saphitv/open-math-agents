from pathlib import Path
import sys
w=Path('.oma/work')
parts=lambda k:(w/f'BSDLow{k}.part').read_text()
trial=len(sys.argv)>1
s='import Mathlib\nimport FormalConjectures.Wikipedia.HasseWeil\n\n/-!\n# Two rank-zero examples for the number-field BSD upper bound\n\nFor nonzero rational t the models are rational rescalings of y²=x³−4x and\ny²=x³−432. Fermat descent for exponents four and three controls their rational\npoints. On the first curve over Q(i), conjugation splits twice each point into\na trace and an anti-invariant difference. Both are 2-torsion. The explicit\ndoubling formulas rule out halves of the three nonzero points of order two.\n\nThe rank conclusions are unconditional. The final analytic comparison assumes\nthe continuation has at worst a simple pole at 1, including the holomorphic case.\n-/\nnamespace BSDLowRank\n'
s+=parts('Quartic')+parts('Cubic')
s+=parts('Quadratic') if not trial else '''def quarticCurve (t : ℚ) : WeierstrassCurve ℚ := ⟨0,0,0,-4*t^4,0⟩
axiom fixed_or_anti_two {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [DecidableEq K] (σ : K ≃ₐ[ℚ] K) (ratfixed : ∀ z : K, σ z = z → ∃ q : ℚ, (q : K) = z) (I : K) (hI : I^2 = -1) (hsI : σ I = -I) (t : ℚ) (ht : t ≠ 0) (P : ((quarticCurve t).baseChange K).toAffine.Point) (hp : WeierstrassCurve.Affine.Point.map (W' := (quarticCurve t).toAffine) σ.toAlgHom P = P ∨ WeierstrassCurve.Affine.Point.map (W' := (quarticCurve t).toAffine) σ.toAlgHom P = -P) : 2 • P = 0
'''
s+=parts('Gaussian')
if not trial and all((w/f'BSDLow{k}.part').exists() for k in ('NoSquare','Half','Torsion')):s+=parts('NoSquare')+parts('Half')+parts('Torsion')
s+=parts('Rank')
if (w/'BSDLowAnalytic.part').exists():s+=parts('Analytic')
s+='\n'+'\n'.join('#print axioms '+k for k in ['gaussian_four','gaussian_two','quartic_rank_zero','cubic_rank_zero','gaussian_rank_zero','quartic_elliptic','cubic_elliptic','simple_pole_bound_of_analytic','h3_on_these_models','gaussian_coordinates'] if ('theorem '+k+' ') in s)+'\nend BSDLowRank\n'
(w/('BSDLowTrial.lean' if trial else 'BSDLowChecked.lean')).write_text(s)
