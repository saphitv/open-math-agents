from pathlib import Path
import re
w=Path('.oma/work')
parts=['import OMAStatements.S_mo_310646','-- Credit: @saphitv\nopen MeasureTheory Set Filter Topology OMA.S_mo_310646']
def src(name):
 s=(w/('MO310646'+name+'.lean')).read_text()
 return '\n'.join(l for l in s.splitlines() if not l.startswith(('import ','namespace ','end OMA.S_mo_310646','open '))).strip()
levels=(w/'MO310646Defs.lean').read_text().split('/-- Swept areas of interior rays')[1].split('end OMA.S_mo_310646')[0].strip().replace('def bisectingLevels','private def bisectingLevels')
parts.append('/-- Swept areas of interior rays '+levels)
for n in ['Area','Levels','Depth']:
 parts.append(re.sub(r'^theorem ', 'private theorem ',src(n).replace('mem_sdiff]', 'Set.mem_sdiff]'),flags=re.M))
parts.extend((w/('MO310646'+n+'.part')).read_text().strip() for n in ['Strict','Finish'])
Path('proofs/mo-310646.lean').write_text('\n\n'.join(parts)+'\n')
