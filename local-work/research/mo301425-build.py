from pathlib import Path
w=Path('.oma/work');ns='OMA.S_mo_301425'
def piece(name):
 return (w/('MO301425'+name+'.lean')).read_text().split('namespace '+ns,1)[1].split('end '+ns)[0].strip()
proof='open scoped ENNReal NNReal\n'+piece('Local')+'\n\nsection\n'+piece('Chords')+'\nend\n\n'+piece('Compact')+'\n'+(w/'mo301425-combine.txt').read_text()
(w/'mo301425-proofbase.txt').write_text(proof)
(w/'MO301425Combined.lean').write_text('import Mathlib\n\nnamespace '+ns+'\n'+(w/'mo301425-defs.txt').read_text()+'\n'+proof+'\n#print axioms lengths_from_stretches\nend '+ns+'\n')
