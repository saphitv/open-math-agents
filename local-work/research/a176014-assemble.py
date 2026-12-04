from pathlib import Path
w=Path('.oma/work')
def read(n):return (w/n).read_text().strip()
def fragment(file,start):
 s=read(file)
 return s[s.index(start):s.index('end CollatzLevels')].strip()
reduction=['import OMAStatements.S_oeis_a176014','/-! A first-hitting-level count and a residue criterion for the Collatz growth constant.\nSource: https://oeis.org/A176014\nCredit: @saphitv\n-/','namespace OMA.R_oeis_a176014_R1','open OMA.S_oeis_a176014 Filter\nopen scoped Topology',read('A176014Hyp.txt'),fragment('A176014Ratio.lean','/-- The level ratio'),read('A176014Main.txt'),'end OMA.R_oeis_a176014_R1']
Path('reductions/oeis-a176014.R1.lean').write_text('\n\n'.join(reduction)+'\n')
proof=['import OMAReductions.R_oeis_a176014_R1','-- Exact Collatz first-hitting levels and their two-step recurrence.\n-- Credit: @saphitv',read('A176014Defs.txt'),fragment('A176014Levels.lean','theorem mem_level_succ'),fragment('A176014Count.lean','theorem card_level_succ'),read('A176014Step.txt')]
Path('proofs/oeis-a176014.R1.H1.lean').write_text('\n\n'.join(proof)+'\n')
