from pathlib import Path
d=Path('.oma/work')
parts=[(d/('MO386375'+n+'.part')).read_text() for n in ('Defs','Grid','Slices','Payoffs','Top')]
header='''/-!
# Finite truthfulness tests for public cake sharing

An admissible report is a finite union of nondegenerate closed intervals in
the unit interval. For a given finite family of protected true preferences,
cut at the endpoints of those preferences and the two current reports. Select
a prefix in each cell of relative length 0, 1/100000, or 2/100000 according
to how many reports contain it. Matching utilities on the finite grid makes
truthful reporting optimal for every protected type against every deviation.
-/'''
parts[0]=parts[0].replace('import OMAStatements.S_mo_386375','import OMAStatements.S_mo_386375\n\n'+header)
end='\n'.join('#print axioms '+n for n in ('exists_grid','slice_grid','realize_profile','finite_truthful','rational_test_obstruction'))
(d/'MO386375Checked.lean').write_text('\n'.join(parts)+'\n'+end+'\n\nend MO386375Finite\n')
