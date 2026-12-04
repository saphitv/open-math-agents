from pathlib import Path
import sys
d=Path('.oma/work')
t=lambda n:(d/f'MO315477{n}.part').read_text()
trial=len(sys.argv)>1
s="""import OMAStatements.S_mo_315477
import Mathlib

/-!
# A column encoding for induced even-degree subgraphs of a grid

Source: https://mathoverflow.net/questions/315477.
The grid definitions come from project statement PR 124748. Its parameters
m and n denote a rectangle with r = m + 2 rows and c = n + 2 columns.

Read each column from top to bottom. Mark an occupied square when the square
above it is unmarked, treating the top boundary as unmarked. A marker pattern
determines its input row by row. Below an unmarked square the next mark tells
us occupancy directly. Below a marked square the even degree of that occupied
square determines its last unseen neighbor. This works for disconnected
subgraphs and isolated vertices as well.

Each column gives a length-r word with no consecutive marks. These words
number F(r+2), so fib_bound_all bounds the total over all sizes by F(r+2)^c.
For k occupied squares there are between ceil(k/2) and k marks. There are
choose(r+1-j,j) column words with j marks. Thus weight_vector_bound can be
evaluated by summing the coefficients of degrees ceil(k/2) through k in

  (sum over j of choose(r+1-j,j) * z^j)^c.

For example, on a four-by-four grid the base polynomial is 1+4z+3z^2.
For k=8 the indicated coefficients of its fourth power sum to 3571. These
bounds count possible encodings and need not give the exact graph count.
-/
namespace GridCode
open OMA.S_mo_315477 Finset
open scoped Classical
"""
for tag in ('Decode','Words','Force'):
 p=d/f'MO315477{tag}.part'
 s+='\n'+(t(tag+'Stub') if trial else t(tag).removeprefix('namespace GridCode\n').removesuffix('end GridCode\n'))+'\n'
s+='\n'+t('Main')
for tag in ('Sum','Families','Weight','Transpose','Golden'):
 if (d/f'MO315477{tag}.part').exists(): s+='\n'+t(tag)
s+='\n'+'\n'.join('#print axioms '+name for name in ['words_weight_card','fib_bound','fib_bound_all','marker_count_bound','two_way_bound','weight_vector_bound','boundedWords_card','golden_bound_all','four_by_four'] if f'theorem {name} ' in s)+'\nend GridCode\n'
(d/('MO315477Trial.lean' if trial else 'MO315477Checked.lean')).write_text(s)
