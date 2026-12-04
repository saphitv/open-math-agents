from fractions import Fraction as Q
from pathlib import Path
A=[
[1,9,5,3,8,10,7,4,2,6],[9,5,3,8,10,7,4,2,6,1],[5,2,8,10,7,4,3,6,1,9],
[3,8,10,7,4,2,6,1,9,5],[8,10,7,5,2,6,1,9,4,3],[10,7,4,2,6,1,9,5,3,8],
[7,4,2,6,1,9,5,3,8,10],[4,3,6,1,9,5,2,8,10,7],[2,6,1,9,5,3,8,10,7,4],[6,1,9,4,3,8,10,7,5,2]]
from math import prod
L=[[int(i==j) for j in range(10)] for i in range(10)]
U=[list(map(Q,row)) for row in A]
for k in range(10):
 for i in range(k+1,10):
  L[i][k]=U[i][k]/U[k][k]
  U[i]=[x-L[i][k]*y for x,y in zip(U[i],U[k])]
det=prod(U[k][k] for k in range(10));assert abs(det)==36860608125
def mat(name,M): return f'def {name} : Matrix (Fin 10) (Fin 10) ℚ := !!['+';\n  '.join(','.join(str(x) for x in row) for row in M)+']\n\n'
p=Path('.oma/work/LatinOrderTen.lean')
s='''import Mathlib

/-! Exact LU certificate for Arthur Queiroz Moura's order-ten Latin square. -/

namespace LatinOrderTen
'''+mat('square',A)+mat('lower',L)+mat('upper',U)+'''theorem latin :
    (∀ i : Fin 10, ∀ v : Fin 10, ∃ j, square i j = (v.val+1 : ℚ)) ∧
    (∀ j : Fin 10, ∀ v : Fin 10, ∃ i, square i j = (v.val+1 : ℚ)) := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem determinant : square.det = SIGNED := by
  have fact : lower * upper = square := by
    ext i j
    exact (show ∀ i j, (lower * upper) i j = square i j by decide +kernel) i j
  have hl : lower.IsLowerTriangular := by
    change ∀ i j : Fin 10, i < j → lower i j = 0
    decide +kernel
  have hu : upper.IsUpperTriangular := by
    change ∀ i j : Fin 10, j < i → upper i j = 0
    decide +kernel
  rw [← fact,Matrix.det_mul,Matrix.det_of_isLowerTriangular _ hl,Matrix.det_of_isUpperTriangular hu]
  decide +kernel

#print axioms latin
#print axioms determinant
end LatinOrderTen
'''.replace('SIGNED',str(det))
p.write_text(s)
