from pathlib import Path
d = Path('.oma/work')
files = ['Points', 'Duplication', 'Polynomials', 'Descent']
parts = []
for name in files:
    text = (d / f'BSD5077{name}.lean').read_text().removeprefix('import Mathlib\n').strip()
    if name == 'Duplication':
        text = '\n'.join(line for line in text.splitlines() if not line.startswith('abbrev E : '))
    parts.append(text)
doc = '''/-!
Explicit integer-independence certificate on the rational elliptic curve
of conductor 5077. The points are from Buhler, Gross and Zagier (1985),
section 2, https://doi.org/10.2307/2007967. This proves the algebraic
conclusion in the odd-order BSD problem for this curve and a = 3.
-/'''
out = 'import Mathlib\n\n' + doc + '\n\n' + '\n\n'.join(parts+[ (d/'BSD5077Complete.part').read_text().strip() ]) + '\n'
(d/'BSD5077.lean').write_text(out)
(d/'BSD5077Audit.lean').write_text(out+'\n#print axioms BSD5077.three_independent_points\n')
