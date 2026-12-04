from pathlib import Path
from itertools import combinations
def search(tokens,visits,history):
    if len(history)==10: return history
    for a,b in combinations(range(5),2):
        x,y=tokens[a],tokens[b]
        if (a,y) in visits or (b,x) in visits: continue
        new=tokens.copy()
        new[a],new[b]=y,x
        h=search(new,visits|{(a,y),(b,x)},history+[(a,b)])
        if h:return h
w=search(list(range(5)),{(i,i) for i in range(5)},[])
print(w)
pre=Path('proofs/mo-510979.R1.H2.lean').read_text().replace('import OMAReductions.R_mo_510979_R1','import OMAStatements.S_mo_510979').split('theorem OMA.solution')[0]
step='''
namespace SwapVisits
open OMA.S_mo_510979

private def fiveBoxTrades : Trades (Fin 5) := WITNESS

private theorem fiveBoxes : ∃ w : Trades (Fin 5), w.length = (5 : ℕ).choose 2 ∧ Complete w := by
  refine ⟨fiveBoxTrades, rfl, ?_⟩
  unfold Complete
  decide

theorem fivePowers (k : ℕ) : ∃ w : Trades (Fin (5 ^ k)),
    w.length = (5 ^ k).choose 2 ∧ Complete w := by
  induction k with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    unfold Complete
    decide
  | succ k ih =>
    rw [pow_succ]
    exact optimal_product ih fiveBoxes

end SwapVisits
'''
step=step.replace('WITNESS',str(w))
d=Path('.oma/work')
(d/'MO510979Five.part').write_text(step)
(d/'MO510979Five.lean').write_text(pre+step+'\n#print axioms SwapVisits.fivePowers\n')
