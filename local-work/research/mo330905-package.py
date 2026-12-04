from pathlib import Path
import re
root=Path('.');w=root/'.oma/work'; src=(w/'MO330905Calc.lean').read_text()
start=src.index('open Complex Real Metric Set');end=src.index('#print axioms')
body=src[start:end]
renames={'r':'radius','tau':'twoPiI','iIdentity':'inner_identity','eIdentity':'outer_identity','iInvO':'inner_reverse_denom','eInvO':'outer_reverse_denom','iInvP':'inner_reverse_poly','eInvP':'outer_reverse_poly','iO_ne':'inner_denom_ne','eO_ne':'outer_denom_ne','iD_ne':'inner_scale_denom_ne','eD_ne':'outer_scale_denom_ne','iH_diff':'inner_holomorphic','eH_diff':'outer_holomorphic','iO':'innerDenom','eO':'outerDenom','iI':'innerReverseDenom','eI':'outerReverseDenom','iP':'innerPoly','eP':'outerPoly','iV':'innerReversePoly','eV':'outerReversePoly','iD':'innerScaleDenom','eD':'outerScaleDenom','iN':'innerNumerator','eN':'outerNumerator','iK':'innerScale','eK':'outerScale','iH':'innerPart','eH':'outerPart','outerFn':'innerValue','mid':'middleFactor'}
for k in range(5):
 renames['iC'+str(k)]='innerCoeff'+str(k)
 renames['eC'+str(k)]='outerCoeff'+str(k)
body=re.sub(r'\b(?:'+'|'.join(re.escape(k) for k in sorted(renames,key=len,reverse=True))+r')\b',lambda m:renames[m.group()],body)
body=body.replace('private theorem recip_split','/-- A cleared polynomial identity splits a rational integrand into its two reciprocal parts. -/\nprivate theorem recip_split')
body=body.replace('private def middleFactor','-- Coefficients for the first contour (in a) and then the second contour (in b).\n-- Each reverse polynomial lists the same coefficients in the opposite order.\nprivate def middleFactor')
body=body.replace('    rw [circleIntegral.integral_const_mul, outer_integral hx, ← neg_mul_eq_neg_mul,\n        ← mul_neg, outer_constant]','    rw [circleIntegral.integral_const_mul, outer_integral hx]\n      rw [neg_mul, ← mul_neg, outer_constant]')
proof='''import OMAStatements.S_mo_330905

/-!
# Rational evaluation of Meir's double contour integral

Source: https://mathoverflow.net/questions/330905
Credit: @saphitv

At each integration, write the integrand on the circle as
`G(z) - G(1/z)/z` with `G` holomorphic on a disk containing both the
circle and its reciprocal. The first term integrates to zero. Inversion
and Cauchy's formula evaluate the second at zero. The polynomial
identities below certify the two decompositions, including at x = 0.
-/

namespace OMA.S_mo_330905

'''+body+'''
theorem OMA.solution : type_of% @OMA.S_mo_330905.main := by
  exact OMA.S_mo_330905.rational_representation
'''
(root/'proofs/mo-330905.lean').write_text(proof)
