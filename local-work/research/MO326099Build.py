from pathlib import Path
import sys
d=Path('.oma/work')
trial=len(sys.argv)>1
parts=['ShortKernel','BoundaryWeights','GcdPeriod']
stubs={
'ShortKernel':'''axiom short_kernel (n h : ℕ) (hh : h < n+1) : (∑ d ∈ Finset.range n, (Complex.exp (2*(Real.pi:ℂ)*Complex.I/((n+1:ℕ):ℂ))) ^ ((d+1)*(h+1))) = (if h=n then (n+1:ℂ) else 0) - 1''',
'BoundaryWeights':'''axiom boundary_weights (n : ℕ) (w : ℕ → ℕ → ℂ) : (∑ h ∈ range (n+1), ∑ j ∈ range (n+1), w h j * ((if h=n then (n+1:ℂ) else 0)-1) * ((if j=n then (n+1:ℂ) else 0)-1)) = (n+1:ℂ)^2*w n n - (n+1:ℂ)*(∑ j ∈ range (n+1), w n j) - (n+1:ℂ)*(∑ h ∈ range (n+1), w h n) + ∑ h ∈ range (n+1), ∑ j ∈ range (n+1), w h j''',
'GcdPeriod':'''axiom gcd_row (q k : ℕ) : (∑ h ∈ Finset.range q, (Nat.gcd (k + (h+1)) q : ℂ)) = ∑ h ∈ Finset.range q, (Nat.gcd (h+1) q : ℂ)
axiom gcd_row_prime {q : ℕ} (hq : q.Prime) : (∑ h ∈ Finset.range q, (Nat.gcd (h+1) q : ℂ)) = 2*(q:ℂ)-1'''}
s='''import OMAStatements.S_mo_326099
import Mathlib

/-!
# The gcd-weighted sum one term short of a full period

The question is https://mathoverflow.net/questions/326099.
The statement follows MBMMurad's formalization in PR 123763.
The finite-sum rearrangement is reused from PR 130721, whose disproof
evaluates complete periods. Here both outer ranges omit the zero residue.
-/
open Finset
open scoped BigOperators
namespace GcdFourier
'''
for tag in parts:
 f=d/('MO326099'+tag+'.part')
 s+='\n'+(stubs[tag] if trial else f.read_text())+'\n'
for tag in ['Pillai','DivisorBound','Rearr','Result']:
 s+='\n'+(d/('MO326099'+tag+'.part')).read_text()
s+='\n'+(d/'MO326099Growth.lean').read_text().split('namespace GcdFourier')[1].split('end GcdFourier')[0]+'\n'
if (d/'MO326099NoBound.part').exists(): s+=(d/'MO326099NoBound.part').read_text()+'\n'
s+='\n'+(d/'MO326099Limit.part').read_text()+'\n'
s+='\n'.join('#print axioms '+t for t in ['one_short','one_short_prime','lower_one_short','normalized_one_short','gcd_sum_divisors','cubic_violates','disproof_on_restricted_range']+(['no_bound_one_short'] if (d/'MO326099NoBound.part').exists() else []))+'\nend GcdFourier\n'
(d/('MO326099Trial.lean' if trial else 'MO326099Checked.lean')).write_text(s)
