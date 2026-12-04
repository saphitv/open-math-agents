from pathlib import Path
import re
w=Path('.oma/work')
ns='OMA.S_mo_328391'
s='import Mathlib\n\nnamespace '+ns+'\n'+(w/'mo328391-group.txt').read_text()+'\nend '+ns+'\n'
body=''
p=(w/'MO328391Character.lean').read_text().split('namespace ',1)[1].split('#print')[0]
p=p[:p.index('theorem tensor_square_multiplicity_two')]
p=p.replace('set_option maxRecDepth 6000\nset_option maxHeartbeats 1600000','')
p=re.sub(r'(?m)^(theorem (?:card_group|trace_mat|sum_square|sum_cube)|private def intRep)',r'set_option maxRecDepth 6000 in\nset_option maxHeartbeats 1600000 in\n\1',p)
body+='namespace '+p+'end MO328391Character\n'
c=(w/'MO328391Centralizers.lean').read_text().split('def fixedCount')[1]
body+='\nnamespace MO328391.Centralizers\nabbrev G := alternatingGroup (Fin 4)\ndef fixedCount'+c.split('def commuting')[0]+c[c.index('def fixedChar'):c.index('#print')]+'end MO328391.Centralizers\n'
iface=(w/'MO328391Interface.lean').read_text()
u=(w/'MO328391Unitarity.lean').read_text().removeprefix('import Mathlib').split('#print')[0]
body+=u+'\n'
body+='\nnamespace '+ns+'\n'+iface[iface.index('/-- If χ'):iface.index('end MO328391Interface')]+'\nend '+ns+'\n'
body+='\nnamespace MO328391Result\n'+(w/'mo328391-connect.txt').read_text()+'\nend MO328391Result\n'
(w/'MO328391Combined.lean').write_text(s+body+'\n#print axioms MO328391Result.group_counterexample\n')
(w/'mo328391-proof-body.txt').write_text(body)
