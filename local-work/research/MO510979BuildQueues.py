from pathlib import Path
d=Path('.oma/work')
state=(d/'MO510979QueueState.lean').read_text()
res=(d/'MO510979Residues.lean').read_text().split('namespace TwoQueues',1)[1]
cov=(d/'MO510979QueueCover.part').read_text()
extra=(d/'MO510979QueueConclusion.part')
s=state+'\nnamespace TwoQueues'+res+'\n'+cov
if extra.exists():
  box=(d/'MO510979BoxVisits.lean').read_text().split('namespace BoxTradeCounts',1)[1]
  ind=(d/'MO510979Independent.lean').read_text().split('theorem sum_hits_le',1)[1]
  s+='\nnamespace BoxTradeCounts'+box+'\nnamespace BoxTradeCounts\ntheorem sum_hits_le'+ind+'\n'+extra.read_text()
(d/'MO510979TwoQueues.lean').write_text(s)
