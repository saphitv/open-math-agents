import Mathlib

/-! Exact LU certificate for Arthur Queiroz Moura's order-ten Latin square. -/

namespace LatinOrderTen
def square : Matrix (Fin 10) (Fin 10) ℚ := !![1,9,5,3,8,10,7,4,2,6;
  9,5,3,8,10,7,4,2,6,1;
  5,2,8,10,7,4,3,6,1,9;
  3,8,10,7,4,2,6,1,9,5;
  8,10,7,5,2,6,1,9,4,3;
  10,7,4,2,6,1,9,5,3,8;
  7,4,2,6,1,9,5,3,8,10;
  4,3,6,1,9,5,2,8,10,7;
  2,6,1,9,5,3,8,10,7,4;
  6,1,9,4,3,8,10,7,5,2]

def lower : Matrix (Fin 10) (Fin 10) ℚ := !![1,0,0,0,0,0,0,0,0,0;
  9,1,0,0,0,0,0,0,0,0;
  5,43/76,1,0,0,0,0,0,0,0;
  3,1/4,209/257,1,0,0,0,0,0,0;
  8,31/38,48/257,2351/990,1,0,0,0,0,0;
  10,83/76,-5/257,1223/330,2361/409,1,0,0,0,0;
  7,59/76,-15/257,-2/45,-6952/2863,-96587/146944,1,0,0,0;
  4,33/76,161/257,653/198,22805/2863,26291/18368,-106072/133539,1,0,0;
  2,3/19,-90/257,-1373/330,-3711/409,-989/656,100192/133539,-13217587/5058814,1,0;
  6,53/76,315/257,668/165,20544/2863,152361/146944,4371/6359,7066143/5058814,-1839631/5029711,1]

def upper : Matrix (Fin 10) (Fin 10) ℚ := !![1,9,5,3,8,10,7,4,2,6;
  0,-76,-42,-19,-62,-83,-59,-34,-12,-53;
  0,0,257/38,23/4,79/38,73/76,105/76,199/38,-42/19,683/76;
  0,0,0,-495/257,-1591/257,-2064/257,-353/257,-1737/257,2004/257,-1814/257;
  0,0,0,0,2863/990,4159/330,-1913/495,2179/110,-3352/165,13187/990;
  0,0,0,0,0,-20992/409,12622/409,-35611/409,34534/409,-18273/409;
  0,0,0,0,0,0,133539/10496,-1135825/146944,712921/73472,1812317/146944;
  0,0,0,0,0,0,0,-12647035/934773,29490995/934773,-8127010/934773;
  0,0,0,0,0,0,0,0,276634105/5058814,-21846055/5058814;
  0,0,0,0,0,0,0,0,0,-134038575/5029711]

theorem latin :
    (∀ i : Fin 10, ∀ v : Fin 10, ∃ j, square i j = (v.val+1 : ℚ)) ∧
    (∀ j : Fin 10, ∀ v : Fin 10, ∃ i, square i j = (v.val+1 : ℚ)) := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem determinant : square.det = -36860608125 := by
  have fact : lower * upper = square := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hl : lower.IsLowerTriangular := by
    change ∀ i j : Fin 10, i < j → lower i j = 0
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hu : upper.IsUpperTriangular := by
    change ∀ i j : Fin 10, j < i → upper i j = 0
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [← fact,Matrix.det_mul,Matrix.det_of_isLowerTriangular _ hl,Matrix.det_of_isUpperTriangular hu]
  decide +kernel

#print axioms latin
#print axioms determinant
end LatinOrderTen
