from pathlib import Path
w=Path('.oma/work')
ns='OMA.S_mo_302352'
def slice_file(name):
 s=(w/name).read_text()
 return s.split('namespace '+ns,1)[1].split('end '+ns)[0].strip()
b=slice_file('MO302352Body.lean')
bs,bp=b.split('theorem body_nonempty',1)
g=slice_file('MO302352Grid.lean')
gp=g[g.index('private noncomputable def indexInterval'):]
sp=slice_file('MO302352Squeeze.lean').split('/-- In dimension one')[0]
statement=bs+(w/'mo302352-defs.txt').read_text()
proof='open Polynomial Filter Topology\n\n'+'theorem body_nonempty'+bp+'\n'+gp+'\n'+sp+'\n'+(w/'mo302352-generic.txt').read_text()
(w/'mo302352-statedefs.txt').write_text(statement)
(w/'mo302352-proofbase.txt').write_text(proof)
(w/'MO302352Combined.lean').write_text('import Mathlib\nnamespace '+ns+'\n'+statement+proof+'\nend '+ns+'\n')
