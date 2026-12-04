import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
For the question whether 2^x and 3^x can both be integers at irrational x,
it suffices to consider a pair whose first entry is minimal. Removing a
factor of 2 and 3 together, or taking a common integer root, would give a
smaller pair.
-/

namespace ParallelExp

def Candidate (m : ℕ) : Prop :=
  ∃ x : ℝ, ∃ n : ℕ, Irrational x ∧ (2 : ℝ)^x = m ∧ (3 : ℝ)^x = n

private theorem numerator_gt_one {x : ℝ} {m : ℕ}
    (hx : Irrational x) (hm : (2 : ℝ)^x = m) : 1 < m := by
  have hpos : 0 < m := by
    exact_mod_cast hm ▸ Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) x
  have hn : m ≠ 1 := by
    intro h
    have hm' : (2:ℝ)^x = (2:ℝ)^(0:ℝ) := by simpa [h] using hm
    have hz : x = 0 := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp hm'
    exact hx ⟨0, by simp [hz]⟩
  omega

private theorem shifted {x : ℝ} (hx : Irrational x) : Irrational (x-1) := by
  rintro ⟨q,hq⟩
  apply hx
  refine ⟨q+1,?_⟩
  push_cast
  linarith

private theorem divided {x : ℝ} (hx : Irrational x) {k : ℕ} (hk : k ≠ 0) :
    Irrational (x/(k:ℝ)) := by
  rintro ⟨q,hq⟩
  apply hx
  refine ⟨q*k,?_⟩
  push_cast
  exact (eq_div_iff (by exact_mod_cast hk)).mp hq

/-- If an irrational solution exists, one has primitive integer outputs.
There is no common power of degree at least two, and 2 and 3 do not divide
the corresponding outputs simultaneously. -/
theorem exists_primitive (hasCandidate : ∃ m, Candidate m) :
    ∃ x : ℝ, ∃ m n : ℕ, Irrational x ∧
      (2:ℝ)^x = m ∧ (3:ℝ)^x = n ∧
      (∀ a < m, ¬ Candidate a) ∧
      ¬ (2 ∣ m ∧ 3 ∣ n) ∧
      (∀ k : ℕ, 2 ≤ k → ¬ ∃ a b : ℕ, a^k = m ∧ b^k = n) := by
  classical
  let m := Nat.find hasCandidate
  have hmin : ∀ a < m, ¬ Candidate a := fun a ha => Nat.find_min hasCandidate ha
  obtain ⟨x,n,hx,hm,hn⟩ := Nat.find_spec hasCandidate
  change (2 : ℝ)^x = (m : ℝ) at hm
  have hmgt : 1 < m := numerator_gt_one hx hm
  refine ⟨x,m,n,hx,hm,hn,hmin,?_,?_⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have hm' : (2:ℝ)^(x-1) = a := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one, hm, ha, Nat.cast_mul] <;> norm_num
    have hn' : (3:ℝ)^(x-1) = b := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<3), Real.rpow_one, hn, hb, Nat.cast_mul] <;> norm_num
    exact hmin a (by omega) ⟨x-1,b,shifted hx,hm',hn'⟩
  · intro k hk
    rintro ⟨a,b,ha,hb⟩
    have hk0 : k ≠ 0 := by omega
    have roots (p : ℝ) (hp : 0 ≤ p) (c d : ℕ) (h : p^x = d) (hcd : c^k = d) :
        p ^ (x/(k:ℝ)) = c := by
      rw [div_eq_mul_inv, Real.rpow_mul hp, h, ← hcd, Nat.cast_pow,
        Real.pow_rpow_inv_natCast (by positivity) hk0]
    have hm' := roots 2 (by norm_num) a m hm ha
    have hn' := roots 3 (by norm_num) b n hn hb
    have hagt : 1 < a := by
      by_contra! hle
      interval_cases a <;> simp [hk0] at ha <;> omega
    have halt : a < m := by
      rw [← ha]
      conv_lhs => rw [← pow_one a]
      exact Nat.pow_lt_pow_right hagt (by omega)
    exact hmin a halt ⟨x/(k:ℝ),b,divided hx hk0,hm',hn'⟩

#print axioms exists_primitive

end ParallelExp
