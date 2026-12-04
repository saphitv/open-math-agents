from pathlib import Path
w=Path('.oma/work'); ns='OMA.S_mo_301381'
read=lambda file:(w/file).read_text()
def splitfile(name,marker):
 s=read('MO301381'+name+'.lean').split('namespace '+ns,1)[1].split('end '+ns)[0];i=s.index(marker);return s[:i].strip(),s[i:].strip()
def section(s):return '\nsection\n'+s+'\nend\n'
p,pp=splitfile('Partitions','private theorem represent_labels')
c,cp=splitfile('Cover','omit [LinearOrder E]')
l,lp=read('mo301381-labeled-piece.txt').split('private theorem pairMask_id',1)
r,rp=splitfile('Relabel','private theorem moveEdge_one');r=r[r.index('/-- Relabel'):]
f,fp=splitfile('OrbitFast','private theorem mem_orbitOf')
o,op=splitfile('Orbit','theorem mem_orbitReps')
rules=read('mo301381-goal.txt')
statement=p+'\n'+section(c)+'\n'+l+'\n'+r+'\n'+section(f)+'\n'+read('mo301381-keys.txt')+'\n'+rules
body=pp+'\n'+section('variable {E : Type*} [LinearOrder E]\n'+cp)+'\nlocal instance edgeOrderProof (n : ℕ) : LinearOrder (Edge n) := edgeOrder n\n\nprivate theorem pairMask_id'+lp+'\n'+rp+'\n'+section('variable {A G : Type*} [LinearOrder A] [Fintype G]\n'+fp)+section(o+'\n'+op)
body += read('mo301381-rounds-proof.txt')
header='''import Mathlib

/-!
# Generating sets of partitions in which every pair occurs together once

Source: https://mathoverflow.net/questions/301381 (Lisa Vibbert)
Credit: @saphitv

A round is a partition of the participants. Its pair set consists of the
distinct participants that meet in that round. This encodes singleton
blocks implicitly. Two participants are in the same block precisely when
they coincide or their pair is present.

We follow the written definition: the all-singleton round, whose pair set is
empty, can be added or removed independently. A round containing everyone
is also allowed. Thus the tentative counts in the question do not serve as
constraints on the generator.

The search extends partitions one participant at a time. It branches on a
still-uncovered pair, tries only compatible rounds containing that pair, and
then removes all pairs covered by the chosen round. At the last stage it
selects a representative and removes its entire orbit of label permutations.
-/

'''
Path('statements/mo-301381.lean').write_text(header+'namespace '+ns+'\n\n'+statement+'\nend '+ns+'\n')
Path('proofs/mo-301381.lean').write_text('import OMAStatements.S_mo_301381\n\nnamespace '+ns+'\n\n'+body+'\nend '+ns+'\n\nopen '+ns+'\n\ntheorem OMA.solution : type_of% @OMA.S_mo_301381.main := by\n'+read('mo301381-solution.txt'))
