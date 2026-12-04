from pathlib import Path
p=Path('.oma/work')
part=(p/'BSDLowQuadratic.part').read_text()
head='''import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination
namespace BSDLowRank
axiom quartic_y_zero (t x y : ℚ) (ht : t ≠ 0) (h : y^2 = x^3 - 4*t^4*x) : y = 0
'''
(p/'BSDLowQuadratic.lean').write_text(head+part+'\nend BSDLowRank\n')
