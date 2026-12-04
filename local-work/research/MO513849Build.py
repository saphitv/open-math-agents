from pathlib import Path
d=Path('.oma/work')
parts=[(d/('MO513849'+n+'.part')).read_text() for n in ('Defs','Cross','Triangle','Count','Top','Cube','Optimal','Density')]
header='''/-!
# Ternary palettes for triangle-free edge colorings

The ternary constant-weight construction and its rate are Theorem 3.1 of
Fabian Arevalo, https://fabianarevalo.com/chromatic-ramsey (2026). It addresses
the rate in Will Sawin's question, https://mathoverflow.net/questions/513849.
The remaining lemmas characterize the restriction imposed by complete binary
blocks that use the first differing coordinate to color every internal edge.
-/'''
parts[0]=parts[0].replace('import OMAStatements.S_mo_513849','import OMAStatements.S_mo_513849\n\n'+header)
end='\n'.join('#print axioms '+n for n in ('antichain_good','ternary_layer_lower','ternary_polynomial_loss','ternary_growth_rate','first_difference_saturated','nested_palette_obstruction','full_blocks_antichain','full_block_bound','block_family_card','layer_concentration','full_block_density_zero'))
(d/'MO513849Checked.lean').write_text('\n'.join(parts)+'\n'+end+'\n\nend PaletteRamsey\n')
