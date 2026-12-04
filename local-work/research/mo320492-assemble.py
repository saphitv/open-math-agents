from pathlib import Path
w=Path('.oma/work');ns='OMA.S_mo_320492'
def piece(name,start):
 t=(w/('MO320492'+name+'.lean')).read_text()
 return t[t.index(start):t.index('end '+ns)].strip()
proof=f'import OMAStatements.S_mo_320492\n\nnamespace {ns}\n\nopen MeasureTheory Set Filter Topology ProbabilityTheory\n\n'
proof+=piece('Dictionary','private theorem combination_energy')+'\n\n'
proof+='private noncomputable '+(w/'mo320492-hinge.txt').read_text().splitlines()[0]+'\n\n'
proof+=piece('Moments','private theorem hinge_deriv_pos')+'\n\n'
proof+=piece('Sine','private theorem gaussian_cos_nonneg')+'\n\n'
proof+=(w/'mo320492-bridge.txt').read_text()+f'\nend {ns}\n\nopen {ns}\n\n'
proof+='''theorem OMA.solution : type_of% @OMA.S_mo_320492.main := by
  refine ⟨?_, fun μ _ _ hz hm K => relu_sharp μ hz hm K, sine_obstruction⟩
  intro n r μ _ σ w
  exact readout_bound μ (fun i => ridge σ (w i))
'''
Path('proofs/mo-320492.lean').write_text(proof)
