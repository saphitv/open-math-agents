from pathlib import Path
w=Path('.oma/work')
s=(w/'mo328391-header.txt').read_text()+'\n'+(w/'mo328391-group.txt').read_text()
h=(w/'MO328391Hopf.lean').read_text().split('namespace MO328391Hopf\n',1)[1].rsplit('end MO328391Hopf',1)[0]
h=h.replace('open scoped TensorProduct Coalgebra\n','open scoped TensorProduct Coalgebra Matrix\n')
if 'noncomputable section' in h and not h.rstrip().endswith('end'):
 h += 'end\n\n'
s+='\nnamespace Hopf\n'+h+'end Hopf\n\n/-- The two universal equal-multiplicity assertions. -/\ntheorem main : GroupEquality ∧ Hopf.hopfMultiplicityQuestion := by\n  sorry\n\nend OMA.S_mo_328391\n'
Path('statements/mo-328391.lean').write_text(s)
proof='import OMAStatements.S_mo_328391\n\n'+(w/'mo328391-proof-body.txt').read_text()+'\ntheorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328391.main) :=\n  fun h => MO328391Result.group_counterexample h.1\n'
Path('proofs/mo-328391.lean').write_text(proof)
