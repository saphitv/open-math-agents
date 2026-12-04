from pathlib import Path
d=Path('.oma/work')
s='import Mathlib\nnamespace APPacking\nopen Finset\n'+(d/'MO304295Defs.part').read_text()+'\n'+(d/'MO304295Exact.part').read_text()+'\nend APPacking\n'
(d/'MO304295Exact.lean').write_text(s)
