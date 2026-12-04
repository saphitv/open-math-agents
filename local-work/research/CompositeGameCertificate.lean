import OMAStatements.S_mo_268929

namespace CompositeGameCertificate
open OMA.S_mo_268929

abbrev Pr := {p : ℕ // p.Prime}
def vals (l : List Pr) := l.map Subtype.val

theorem prod_pos (l : List Pr) : 0 < (vals l).prod := by
  induction l with
  | nil => decide
  | cons p l ih => exact Nat.mul_pos p.property.pos ih

theorem factors (l : List Pr) : (vals l).prod.primeFactors = (vals l).toFinset := by
  induction l with
  | nil => simp [vals]
  | cons p l ih =>
    change (p.val :: vals l).prod.primeFactors = (p.val :: vals l).toFinset
    rw [List.prod_cons, List.toFinset_cons]
    rw [Nat.primeFactors_mul p.property.ne_zero (prod_pos l).ne', p.property.primeFactors, ih]
    simp

theorem binpow {M : Type*} [Monoid M] (e : ℕ) (a : M) : npowBinRec e a = a ^ e := by
  induction e with
  | zero => rw [npowBinRec_zero, pow_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

theorem certifyPrime (p a : ℕ) (l : List Pr) (hp : 2 ≤ p)
    (fac : (vals l).prod = p-1)
    (pow1 : npowBinRec (p-1) (a : ZMod p) = 1)
    (powers : l.all (fun q => decide (npowBinRec ((p-1)/q.val) (a : ZMod p) ≠ 1)) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p) (by simpa only [binpow] using pow1)
  intro q hq hdiv
  have hpos : p-1 ≠ 0 := by omega
  have hmem := Nat.mem_primeFactors.mpr ⟨hq,hdiv,hpos⟩
  rw [← fac, factors] at hmem
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  simpa only [binpow, decide_eq_true_eq] using List.all_eq_true.mp powers z hz

theorem certifyColor {n k : ℕ} (l : List Pr) (fac : (vals l).prod = n)
    (cnt : (vals l).toFinset.card = k) : omega n = k := by
  simpa only [omega, ← fac, factors] using cnt

def First (k s y : ℕ) : Prop := s ≤ y ∧ omega y = k ∧ ∀ j, s ≤ j → j < y → omega j ≠ k

theorem hit {k y} (h : omega y = k) : First k y y :=
  ⟨le_rfl,h,fun _ h₁ h₂ => (h₂.not_ge h₁).elim⟩

theorem skip {k s y b} (h : omega s = b) (ne : b ≠ k) (rest : First k (s+1) y) :
    First k s y := by
  refine ⟨Nat.le_trans (by omega : s ≤ s+1) rest.1,rest.2.1,?_⟩
  intro j hj hlt
  rcases eq_or_lt_of_le hj with rfl | hj
  · exact h ▸ ne
  · exact rest.2.2 j hj hlt

theorem move {m k y} (h : omega m = k) (f : First k (m+1) y) : step m = m+y := by
  apply congrArg (m+·)
  let S := {t : ℕ | m < t ∧ omega t = omega m}
  have mem : y ∈ S := ⟨f.1,f.2.1.trans h.symm⟩
  have ht : sInf S ∈ S := Nat.sInf_mem ⟨y,mem⟩
  apply le_antisymm (Nat.sInf_le mem)
  by_contra! bad
  exact f.2.2 _ ht.1 bad (ht.2.trans h)

def Run (n length finish : ℕ) : Prop :=
  (∀ i < length, 2 ≤ omega (step^[i] n)) ∧ step^[length] n = finish

theorem zero (n : ℕ) : Run n 0 n := ⟨by simp,rfl⟩

theorem more {m k t h y} (c : omega m = k) (good : 2 ≤ k) (eqn : step m = t)
    (rest : Run t h y) : Run m (h+1) y := by
  constructor
  · rintro (_|i) hi
    · simpa only [Function.iterate_zero_apply, c] using good
    · rw [Function.iterate_succ_apply, eqn]
      exact rest.1 i (by omega)
  · rw [Function.iterate_succ_apply, eqn]
    exact rest.2

end CompositeGameCertificate
