from pathlib import Path
d=Path('.oma/work')
contents='import OMAStatements.S_oeis_a399375\n\nnamespace PrimeShiftWork\n\nopen OMA.S_oeis_a399375\n'
for key in ['Count','Binary','Prime']:
    s=(d/f'A399375{key}.lean').read_text()
    contents+='\n'+s[s.index('theorem')-(8 if 'private theorem' in s[:s.index('theorem')+7] else 0):s.rindex('end PrimeShiftWork')].strip()+'\n'
contents+='\n'+(d/'A399375Square.txt').read_text()+'\nend PrimeShiftWork\n'
(d/'A399375Whole.lean').write_text(contents)
