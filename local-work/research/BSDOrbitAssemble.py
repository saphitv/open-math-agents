from pathlib import Path
d=Path('.oma/work')
text='import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3\n\n/-! Exact image sizes for cocycles split over a subgroup of index equal to the period. -/\n'
for key in ['Cosets','Translate','Criterion']:
 s=(d/f'BSDOrbit{key}.lean').read_text()
 if key=='Cosets': s=s[:s.index('/-- A crossed homomorphism')]+s[s.index('/-- The zero fibre'):]
 text+='\n'+s[s.index('namespace BSDOrbit'):].strip()+'\n'
text+='\n'+(d/'BSDOrbitJoin.txt').read_text()
(d/'BSDOrbitCertificate.lean').write_text(text)
