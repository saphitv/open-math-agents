from pathlib import Path
d=Path('.oma/work')
cases=[(2905807,97,1,[(5,4),(13,1),(61,1),(97,1),(137,1),(641,1)]),(3319597,37,1,[(5,1),(13,2),(37,1),(41,3),(2557,1)]),(3456127,37,1,[(5,1),(37,1),(41,1),(61,3),(3469,1)]),(3636443,13,2,[(5,3),(13,2),(29,2),(61,1),(6101,1)])]
def body(p,q,e,L):
 patterns = " | ".join("rfl" for _ in L)
 return f'''theorem central_{p} {{G : Type*}} [Group G] (hG : Nat.card G = ({p}^2+1)/2)
    (P : Sylow {q} G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime {q}) := ⟨by decide⟩
  exact central_of_checks (d := {e}) P hG (by decide) (by decide) (by decide)
    {str(L)} (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z ({patterns}) <;> norm_num) (by decide)
'''
(d/'MO158476Cases.part').write_text('\n'.join(body(*c) for c in cases))
stub="""axiom normalizer_centralizes {G : Type*} [Group G] [Finite G] {n q : ℕ} [Fact q.Prime] (P : Sylow q G) (hG : Nat.card G = n) (hpab : (P : Subgroup G) ≤ centralizer (P : Set G)) (hin : ∀ r, r.Prime → r ∣ n → r ≠ q → Avoid n r q) : normalizer (P : Set G) ≤ centralizer (P : Set G)
axiom complement_centralizes {G : Type*} [Group G] [Finite G] {n q : ℕ} [Fact q.Prime] (P : Sylow q G) (K : Subgroup G) [K.Normal] (hG : Nat.card G = n) (hK : ¬ q ∣ Nat.card K) (hout : ∀ r, r.Prime → r ∣ n → r ≠ q → Avoid n q r) : K ≤ centralizer (P : Set G)
"""
import sys
partial=len(sys.argv)>1
def read(n):return (d/f'MO158476{n}.part').read_text()
out=read('Defs')+'\n'+read('Top')+'\n'+(stub if partial else '\n'.join(read(n) for n in ['Fixed','Normalizer','Complement']))+'\n'+read('Conclusion')+'\n'+read('Cases')+'\n'+read('Witness')+'\n'
out+='\n'.join('#print axioms '+n for n in ['central_sylow','four_cases']+['central_'+str(x[0]) for x in cases])+'\n\nend SylowIsolation\n'
(d/('MO158476Trial.lean' if partial else 'MO158476Checked.lean')).write_text(out)
