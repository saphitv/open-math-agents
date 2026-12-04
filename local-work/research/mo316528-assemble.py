from pathlib import Path
w=Path('.oma/work')
def fragment(file,start):
 s=(w/file).read_text()
 return s[s.index('theorem '+start):s.index('end OMA.S_mo_316528')].strip()
ball=(w/'mo316528-ballpart.txt').read_text().strip()
parts=['import OMAStatements.S_mo_316528','namespace OMA.S_mo_316528','open MeasureTheory\nopen scoped ENNReal',fragment('MO316528Hit.lean','selected_hit_le'),fragment('MO316528Cell.lean','cell_volume'),ball[:ball.index('theorem slice_joint')] + ball[ball.index('theorem slice_swap'):],(w/'mo316528-bridge.txt').read_text().strip()]
Path('proofs/mo-316528.lean').write_text('\n\n'.join(parts)+'\n')
