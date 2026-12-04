from pathlib import Path
w=Path('.oma/work');ns='OMA.S_mo_315743'
def part(name,start):
 t=(w/('MO315743'+name+'.lean')).read_text()
 return t[t.index(start):t.index('end '+ns)].strip()
s=f'import OMAStatements.S_mo_315743\n\nnamespace {ns}\n\n'
s+='section\n'+part('Support','open Set InnerProductSpace')+'\nend\n\n'
s+=part('Signs','private def polarity')+'\n\nsection\n'+part('Gaussian','open MeasureTheory ProbabilityTheory Real')+'\nend\n\n'
s+='open Set MeasureTheory ProbabilityTheory\n\n'+(w/'mo315743-angular.txt').read_text()+'\n'+(w/'mo315743-bridge.txt').read_text()+f'\nend {ns}\n\nopen {ns}\n\n'
s+='''theorem OMA.solution : type_of% @OMA.S_mo_315743.main := by
  refine ⟨fun _ _ v _ hm ht => ⟨ordinary_iff v hm ht, contains_iff v hm ht⟩, ?_,
    sphere_estimates, gaussian_transfer, angular_sampling⟩
  intro d m v R t hm hR ht hn h
  exact sign_obstruction v hR ht hn ((contains_iff v hm ht.le).mp h)
'''
Path('proofs/mo-315743.lean').write_text(s)
