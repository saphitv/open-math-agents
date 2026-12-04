from pathlib import Path
import textwrap as tw
d=Path('.oma/work')
s=(d/'DombDeterminant.lean').read_text()
def cut(left,right): return s[s.index(left):s.index(right,s.index(left))]
def nest(s):
    s=s.replace('private theorem ','have ').replace('theorem ','have ')
    return tw.indent(s.strip(),'  ')+'\n'
def body(header,content,orig):
    h,b=orig.split(':= by',1)
    return h+':= by\n'+content+b.lstrip('\n')+'\n'
a=cut('abbrev c ','theorem wrap').replace('abbrev c ','let c ').replace('def term ','let term ')
a=a.replace('lucas (p := p)','lucas')
w=body('',nest(a),cut('theorem wrap','#print axioms wrap').replace('lucas (p := p)','lucas'))
mf=s[s.index('def shift'):s.index('theorem det_circ')].replace('def shift','let shift')
f=body('',nest(mf),cut('theorem det_circ','#print axioms det_circ'))
f=f.replace('M p','Matrix (ZMod p) (ZMod p) (ZMod p)').replace('F p','ZMod p')
h=cut('theorem scaled','theorem neg_sign')
e=cut('theorem neg_sign','theorem determinant')
v='let v (x : ZMod p) : ZMod p := (domb x.val : ZMod p) / 4^x.val\n'
part=body('',tw.indent(v,'  ')+nest(h)+nest(e),cut('theorem determinant','#print axioms determinant'))
part=part.replace('v p ','v ').replace('(v p)','v').replace('negP p','Equiv.neg (ZMod p)').replace(', negP]',']').replace('DombWrap.wrap','wrap').replace('DombCirc.det_circ','det_circ')
part=part.replace('have scaled (hp : 3 < p)','have scaled').replace('using scaled hp','using scaled').replace('have det_scale (hp : 3 < p)','have det_scale').replace(' * det_scale hp',' * det_scale').replace('have neg_sign (hp : 3 < p)','have neg_sign').replace(',neg_sign hp]',',neg_sign]')
extras=cut('private theorem val_fin','theorem scaled')
out='''import OMAStatements.S_mo_368072

/-!
# The two digits of the Domb Hankel determinant

The reduction proves the determinant identity modulo p by converting the
normalized Hankel matrix into a circulant. The remaining arithmetic splits
into the truncated sum evaluation of Mao and Liu (arXiv:2112.00511, Theorems
1.1 and 1.2) and the second digit of the difference. In each hypothesis,
a is an integer representative of the inverse of 4 modulo p².

Credit: @saphitv
-/

namespace OMA.R_mo_368072_R1
open OMA.S_mo_368072 Matrix

/-- The weighted Domb sum evaluated to the precision needed here. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ∀ a : ℤ, 4*a ≡ 1 [ZMOD (p:ℤ)^2] →
    let S := ∑ k ∈ Finset.range p, domb k * a^k
    (∀ x y : ℤ, (p:ℤ) = x^2 + 3*y^2 → S ≡ 4*x^2-2*p [ZMOD (p:ℤ)^2]) ∧
    (p % 3 = 2 → S ≡ 0 [ZMOD (p:ℤ)^2])

/-- The first-order correction after removing the signed weighted sum.
The proof below establishes exact divisibility of the numerator by p. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ∀ a : ℤ, 4*a ≡ 1 [ZMOD (p:ℤ)^2] →
    let S := ∑ k ∈ Finset.range p, domb k * a^k
    (p:ℤ) ∣ (hankelDet p - jacobiSym (-1) p * S) / p

variable {p : ℕ} [Fact p.Prime]

'''
out+=w+'\n'+f+'\n'+extras+part
out+='''
theorem main : H1 → H2 → type_of% @OMA.S_mo_368072.main := by
  intro hsum hdigit p prime hp
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega : p ≠ 2)
  let a : ℤ := -(k:ℤ)*((k:ℤ)+1)
  have he : (p:ℤ) = 2*(k:ℤ)+1 := by exact_mod_cast hk
  have ha : 4*a ≡ 1 [ZMOD (p:ℤ)^2] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨1,?_⟩
    dsimp [a]
    rw [he]
    ring
  let S := ∑ i ∈ Finset.range p, domb i*a^i
  have h4 : (4:ZMod p)*(a:ZMod p) = 1 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      (ha.of_dvd (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)))
    push_cast at h
    exact h
  have digit0 : (p:ℤ) ∣ hankelDet p - jacobiSym (-1) p * S := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [sub_eq_zero, determinant hp]
    congr 1
    dsimp [S]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    have inv : (a:ZMod p) = (4:ZMod p)⁻¹ := by field_simp; linear_combination h4
    rw [inv, inv_pow, div_eq_mul_inv]
  have hmul := Int.ediv_mul_cancel digit0
  obtain ⟨t,ht⟩ := hdigit p prime hp a ha
  change (hankelDet p - jacobiSym (-1) p * S) / p = (p:ℤ)*t at ht
  rw [ht] at hmul
  have eqn : jacobiSym (-1) p*S ≡ hankelDet p [ZMOD (p:ℤ)^2] :=
    Int.modEq_iff_dvd.mpr ⟨t, by rw [← hmul]; ring⟩
  obtain ⟨splitCase,inertCase⟩ := hsum p prime hp a ha
  constructor
  · intro x y hxy
    exact eqn.symm.trans ((splitCase x y hxy).mul_left _)
  · intro h
    simpa using eqn.symm.trans ((inertCase h).mul_left (jacobiSym (-1) p))

end OMA.R_mo_368072_R1
'''
Path('reductions/mo-368072.R1.lean').write_text(out)
