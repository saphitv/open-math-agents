from pathlib import Path
d=Path('.oma/work')
s=(d/'MO510979Lower.lean').read_text()
inspect=s[s.index('private lemma length_arrivals'):s.index('theorem lower_bound')]
inspect=inspect.replace('private lemma ', 'have ').replace(' {n : ℕ}', '')
lb=s[s.index('theorem lower_bound'):s.index('end SwapVisits')].split('  classical\n')
local="""  let arrivals (state : Fin n → Fin n) (w : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
    w.foldr (fun p cont st =>
      let next := fun j => st (Equiv.swap p.1 p.2 j)
      (p.1, next p.1) :: (p.2, next p.2) :: cont next) (fun _ => []) state
"""
before="""import OMAStatements.S_mo_510979
import Mathlib

/-!
# Multiplicative reduction for optimal token trades

Each swap adds at most two new box/token visits, so the counting bound holds for
every size. For odd sizes at least five, strong induction and product closure
reduce attainability to primes, three times a prime, and twenty-seven.

Credit: @saphitv
-/

namespace OMA.R_mo_510979_R1

open OMA.S_mo_510979

"""
count='private '+lb[0]+'  classical\n'+local+'\n'.join('  '+l if l else '' for l in inspect.splitlines())+'\n'+lb[1]
# Keep the fold combinator folded in the induction hypothesis after reducing a cons.
count=count.replace('=> simp [arrivals, ih, Nat.mul_add]', '=>\n      change (arrivals (fun j => state (Equiv.swap p.1 p.2 j)) w).length + 1 + 1 = 2 * (w.length + 1)\n      rw [ih (fun j => state (Equiv.swap p.1 p.2 j))]\n      omega')
s=before+count+(d/'MO510979Seeds.part').read_text()
Path('reductions/mo-510979.R1.lean').write_text(s)
proof='import OMAReductions.R_mo_510979_R1\nimport Mathlib\n\n/-!\n# Optimal token trades on a product of two finite sets\n\nFirst run the inner schedule on every row. For each outer trade, exchange the two\nrows column by column, then run an inner schedule in each newly arrived row.\n-/\n'+(d/'MO510979ProductBody.part').read_text()+'\ntheorem OMA.solution : OMA.R_mo_510979_R1.H2 := by\n  intro m n hm hn\n  exact SwapVisits.optimal_product hm hn\n'
Path('proofs/mo-510979.R1.H2.lean').write_text(proof)
