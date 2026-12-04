from pathlib import Path
from itertools import permutations
from math import prod
p=Path(__file__).parent; n=8
x=['x 0']+[f'(x {i} - x {i-1})' for i in range(1,n)]
fast=f'private def weight{n} (x : Fin {n} → ℤ) : ℤ :=\n'+''.join(f'  let d{i} := {v}\n' for i,v in enumerate(x))+'  '+' *\n  '.join('('+' * '.join(f'(d{j} - d{i})' for j in range(i+1,n))+')' for i in range(n-1))+'\n'
fast+='''
private theorem weight8_eq (x : Fin 8 → ℤ) : weight x = weight8 x := by
  simp [weight, weight8, Fin.prod_univ_succ, Fin.prod_Ioi_succ,
    Fin.val_succ, Fin.reduceFinMk, mul_assoc]

private def group8 (p : Fin 8) : ℤ :=
  (if p = 0 then 1 else -1) * byFirst 7
    (fun j => ((Equiv.swap 0 p j.succ).val : ℤ) + 1)
    (fun y => weight8 (Fin.cons ((p.val : ℤ) + 1) y))

private theorem sum_group8 : integerSum 8 = ∑ p, group8 p := by
  rw [integerSum_eq_fold, show (@weight 8) = weight8 from funext weight8_eq, byFirst]
  all_goals rfl
'''
vals=[0]*n
for xs in permutations(range(1,n+1)):
 ds=[xs[0]]+[b-a for a,b in zip(xs,xs[1:])]; inv=sum(a>b for i,a in enumerate(xs) for b in xs[i+1:]); vals[xs[0]-1]+=(-1)**inv*prod(b-a for i,a in enumerate(ds) for b in ds[i+1:])
print(vals, sum(vals))
checks=[f'\nset_option maxRecDepth 24000 in\nset_option maxHeartbeats 11000000 in\nprivate theorem group8_{i} : group8 {i} = {v} := by decide +kernel\n' for i,v in enumerate(vals)]
finish=f'\ntheorem sum_dim_8 : integerSum 8 = {sum(vals)} := by\n  rw [sum_group8]\n  norm_num [Fin.sum_univ_succ, '+', '.join('group8_'+str(i) for i in range(n))+']\n\ntheorem dim_eight_nonzero : D 8 ≠ 0 := (nonzero_iff 8).mpr (by rw [sum_dim_8]; decide)\n#print axioms dim_eight_nonzero\n'
base=''.join((p/f'MO385398Seven{x}.part').read_text() for x in ('Base','Fold'))
(p/'MO385398SevenEightOne.lean').write_text(base+fast+checks[0]+'end OMA.R_mo_385398_R1\n')
(p/'MO385398SevenEightAll.lean').write_text(base+fast+''.join(checks)+finish+'end OMA.R_mo_385398_R1\n')
