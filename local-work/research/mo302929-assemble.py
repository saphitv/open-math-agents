from pathlib import Path
w=Path('.oma/work')
ns='OMA.S_mo_302929'
common=(w/'mo302929-common.txt').read_text().replace('def JoinCount','noncomputable def JoinCount').replace('def MeetCount','noncomputable def MeetCount')
s="""import Mathlib

/-!
# A largest lattice of bounded VC dimension

Source: https://mathoverflow.net/questions/302929 (Bogdan Chornomaz, Lviv Scottish Book)
Original manuscript: https://www.math.lviv.ua/szkocka/images/1/image88.jpg
Credit: @saphitv

The manuscript takes the product of k copies of the (n+1)-element chain.
A largest lattice means one of maximum cardinality among the eligible finite
lattices. Ties are allowed. For lattice VC dimension we use shattering in the
canonical representation by sets of join-irreducibles below each element,
as in Chornomaz, “Extremal problems for lattices with bounded VC dim”, slide 5.
-/

namespace OMA.S_mo_302929

"""+common+"""
/-- The grid is the product of k copies of the chain with n+1 elements. -/
abbrev Grid (n k : ℕ) := Fin k → Fin (n + 1)

def Admissible (L : Type*) [Lattice L] (n k : ℕ) : Prop :=
  VCAtMost L k ∧ JoinCount L ≤ n * k ∧ MeetCount L ≤ n * k

theorem main : ∀ n k : ℕ, 0 < n → 0 < k →
    Admissible (Grid n k) n k ∧
    ∀ (L : Type) [Lattice L] [Fintype L] [Nonempty L],
      Admissible L n k → Nat.card L ≤ Nat.card (Grid n k) := by
  sorry

end OMA.S_mo_302929
"""
Path('statements/mo-302929.lean').write_text(s)
vc=(w/'MO302929VC.lean').read_text().split('private theorem vertex_shatter_all',1)[1].split('theorem vertex_shatter_bound',1)[0]
v='private theorem vertex_shatter_all'+vc.strip('\n')+'\n'
p='import OMAStatements.S_mo_302929\n\nnamespace '+ns+'\n\n'+(w/'mo302929-face.txt').read_text()+'\n'+(w/'mo302929-lattice-part.txt').read_text()+'\n'+v+'\n'+(w/'mo302929-bridge.txt').read_text()
Path('proofs/mo-302929.lean').write_text(p)
