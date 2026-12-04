import OMAStatements.S_mo_368072
namespace DombWrap
open OMA.S_mo_368072
variable {p : ℕ} [Fact p.Prime]
abbrev c (p n k : ℕ) : ZMod p := n.choose k

private theorem lucas (a b x y : ℕ) (hx : x < p) (hy : y < p) :
    c p (a*p+x) (b*p+y) = c p x y * c p a b := by
  have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div (n := a*p+x) (k := b*p+y) (p := p))
  rw [Nat.mul_comm a p,Nat.mul_comm b p,Nat.mul_add_div (Fact.out : p.Prime).pos,Nat.mul_add_div (Fact.out : p.Prime).pos] at h
  push_cast at h
  rw [Nat.mul_comm a p,Nat.mul_comm b p]
  simpa [c,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,
    Nat.mul_add_div (Fact.out : p.Prime).pos, Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy] using h

private theorem center (k : ℕ) (hk : k < p) :
    c p (2*(p+k)) (p+k) = 2 * c p (2*k) k := by
  by_cases h : 2*k < p
  · have e := lucas (p := p) 2 1 (2*k) k h hk
    simpa [mul_add, mul_comm (c p (2*k) k),c] using e
  · let r := 2*k-p
    have hr : r < k := by dsimp [r]; omega
    have h₁ := lucas (p := p) 3 1 r k (hr.trans hk) hk
    have h₂ := lucas (p := p) 1 0 r k (hr.trans hk) hk
    have z : c p r k = 0 := by simp [c,Nat.choose_eq_zero_of_lt hr]
    rw [z,zero_mul] at h₁ h₂
    have a : 3*p+r = 2*(p+k) := by dsimp [r]; omega
    have b : 1*p+r = 2*k := by dsimp [r]; omega
    rw [a] at h₁
    rw [b] at h₂
    simp only [Nat.zero_add] at h₂
    simpa [h₂] using h₁

def term (p n k : ℕ) : ZMod p :=
  c p n k ^2 * c p (2*k) k * c p (2*(n-k)) (n-k)

theorem sum_term (n : ℕ) : (domb n : ZMod p) = ∑ k ∈ Finset.range (n+1), term p n k := by
  simp [domb,term,c]

theorem wrap (s : ℕ) (hs : s < p) : (domb (p+s) : ZMod p) = 4 * (domb s : ZMod p) := by
  have below {k : ℕ} (hk : k < p) :
      c p (p+s) k = c p s k := by simpa [c] using lucas (p := p) 1 0 s k hs hk
  have above {k : ℕ} (hk : k < p) :
      c p (p+s) (p+k) = c p s k := by simpa [c] using lucas (p := p) 1 1 s k hs hk
  have left {k : ℕ} (hk : k ≤ s) : term p (p+s) k = 2 * term p s k := by
    rw [term, below (hk.trans_lt hs), show p+s-k=p+(s-k) by omega,center _ (by omega),term]
    ring
  have right {k : ℕ} (hk : k ≤ s) : term p (p+s) (p+k) = 2 * term p s k := by
    rw [term,above (hk.trans_lt hs),center _ (hk.trans_lt hs),show p+s-(p+k)=s-k by omega,term]
    ring
  rw [sum_term,sum_term,show p+s+1=p+(s+1) by omega,Finset.sum_range_add]
  have z : ∑ k ∈ Finset.range p, term p (p+s) k =
      ∑ k ∈ Finset.range (s+1), term p (p+s) k := by
    symm
    apply Finset.sum_subset (Finset.range_mono hs)
    intro k hk hnot
    have h := below (Finset.mem_range.mp hk)
    have hsk : s < k := by simp at hnot; omega
    simp [term,h,c,Nat.choose_eq_zero_of_lt hsk]
  rw [z,Finset.sum_congr rfl (fun k hk => left (by simpa using Finset.mem_range.mp hk)),
    Finset.sum_congr rfl (fun k hk => right (by simpa using Finset.mem_range.mp hk)),← Finset.mul_sum]
  ring
#print axioms wrap
end DombWrap
