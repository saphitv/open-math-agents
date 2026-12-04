from pathlib import Path
d=Path('.oma/work')
base=(d/'MO510979Defs.lean').read_text()
s=base
for f in ['Inner','Rows']:
 t=(d/f'MO510979{f}.lean').read_text()
 s+='\n'+t.split('end SwapVisits',1)[1].lstrip()
s+='\n'+(d/'MO510979Assembly.part').read_text()
if (d/'MO510979Bridge.part').exists():s+='\n'+(d/'MO510979Bridge.part').read_text()
(d/'MO510979ProductBody.part').write_text(s.removeprefix('import Mathlib'))
t=Path('statements/mo-510979.lean').read_text()
s='import Mathlib\n'+t[t.index('namespace OMA.'):t.index('theorem main')]+'end OMA.S_mo_510979\n'+s.removeprefix('import Mathlib')
(d/'MO510979Product.lean').write_text(s+'\n#print axioms SwapVisits.optimal_product\n')
