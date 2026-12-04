from pathlib import Path
d=Path('.oma/work')
f=d/'MO386375TopTrial.lean'
base=(d/'MO386375Defs.part').read_text()
stub=f.read_text().split('axiom exists_grid',1)[1].split('private abbrev cake',1)[0]
f.write_text(base+'axiom exists_grid'+stub+(d/'MO386375Top.part').read_text()+'\nend MO386375Finite\n')
