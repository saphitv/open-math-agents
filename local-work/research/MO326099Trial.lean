import OMAStatements.S_mo_326099
import Mathlib

/-!
# The gcd-weighted sum one term short of a full period

The question is https://mathoverflow.net/questions/326099.
The statement follows MBMMurad's formalization in PR 123763.
The finite-sum rearrangement is reused from PR 130721, whose disproof
evaluates complete periods. Here both outer ranges omit the zero residue.
-/
open Finset
open scoped BigOperators
namespace GcdFourier

axiom short_kernel (n h : ℕ) (hh : h < n+1) : (∑ d ∈ Finset.range n, (Complex.exp (2*(Real.pi:ℂ)*Complex.I/((n+1:ℕ):ℂ))) ^ ((d+1)*(h+1))) = (if h=n then (n+1:ℂ) else 0) - 1

axiom boundary_weights (n : ℕ) (w : ℕ → ℕ → ℂ) : (∑ h ∈ range (n+1), ∑ j ∈ range (n+1), w h j * ((if h=n then (n+1:ℂ) else 0)-1) * ((if j=n then (n+1:ℂ) else 0)-1)) = (n+1:ℂ)^2*w n n - (n+1:ℂ)*(∑ j ∈ range (n+1), w n j) - (n+1:ℂ)*(∑ h ∈ range (n+1), w h n) + ∑ h ∈ range (n+1), ∑ j ∈ range (n+1), w h j

axiom gcd_row (q k : ℕ) : (∑ h ∈ Finset.range q, (Nat.gcd (k + (h+1)) q : ℂ)) = ∑ h ∈ Finset.range q, (Nat.gcd (h+1) q : ℂ)
axiom gcd_row_prime {q : ℕ} (hq : q.Prime) : (∑ h ∈ Finset.range q, (Nat.gcd (h+1) q : ℂ)) = 2*(q:ℂ)-1

lemma rearr (s t : Finset ℕ) (g A : ℕ → ℕ → ℂ) :
    ∑ d ∈ s, ∑ d' ∈ s, ∑ h ∈ t, ∑ h' ∈ t, g h h' * (A d h * A d' h')
      = ∑ h ∈ t, ∑ h' ∈ t, g h h' * ((∑ d ∈ s, A d h) * (∑ d' ∈ s, A d' h')) := by
  have e : ∀ h h', g h h' * ((∑ d ∈ s, A d h) * (∑ d' ∈ s, A d' h'))
      = ∑ d ∈ s, ∑ d' ∈ s, g h h' * (A d h * A d' h') := fun h h' => by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  simp only [e]
  calc ∑ d ∈ s, ∑ d' ∈ s, ∑ h ∈ t, ∑ h' ∈ t, g h h' * (A d h * A d' h')
      = ∑ d ∈ s, ∑ h ∈ t, ∑ d' ∈ s, ∑ h' ∈ t, g h h' * (A d h * A d' h') :=
        Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ h ∈ t, ∑ d ∈ s, ∑ d' ∈ s, ∑ h' ∈ t, g h h' * (A d h * A d' h') := Finset.sum_comm
    _ = ∑ h ∈ t, ∑ d ∈ s, ∑ h' ∈ t, ∑ d' ∈ s, g h h' * (A d h * A d' h') :=
        Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ h ∈ t, ∑ h' ∈ t, ∑ d ∈ s, ∑ d' ∈ s, g h h' * (A d h * A d' h') :=
        Finset.sum_congr rfl fun h _ => Finset.sum_comm


open OMA.S_mo_326099

/-- Exact value with the zero frequency excluded from both outer sums. -/
theorem one_short (n : ℕ) :
    weightedSum n (n+1) = (n+1 : ℂ)^3 -
      (n+1 : ℂ) * ∑ h ∈ range (n+1), (Nat.gcd (h+1) (n+1) : ℂ) := by
  let w (h j : ℕ) : ℂ := Nat.gcd ((h+1)+(j+1)) (n+1)
  let K (h : ℕ) : ℂ := (if h=n then (n+1:ℂ) else 0) - 1
  let A (d h : ℕ) : ℂ := phase (n+1) ^ ((d+1)*(h+1))
  let T : ℂ := ∑ j ∈ range (n+1), (Nat.gcd (j+1) (n+1) : ℂ)
  have row (h : ℕ) : (∑ j ∈ range (n+1), w h j) = T := gcd_row (n+1) (h+1)
  have col : (∑ h ∈ range (n+1), w h n) = T := by
    simpa only [w, Nat.add_comm (n+1)] using row n
  have corner : w n n = n+1 := by simp [w]
  have kernel (h : ℕ) (hh : h ∈ range (n+1)) : (∑ d ∈ range n, A d h) = K h :=
    short_kernel n h (mem_range.mp hh)
  unfold weightedSum
  simp only [pow_add]
  change (∑ d ∈ range n, ∑ d' ∈ range n, ∑ h ∈ range (n+1), ∑ j ∈ range (n+1),
    w h j * (A d h * A d' j)) = _
  rw [rearr]
  calc
    _ = ∑ h ∈ range (n+1), ∑ j ∈ range (n+1), w h j * K h * K j := by
      refine sum_congr rfl fun h hh => sum_congr rfl fun j hj => ?_
      rw [kernel h hh, kernel j hj, mul_assoc]
    _ = _ := by
      rw [boundary_weights n w, corner, col]
      simp_rw [row]
      simp [T]
      <;> ring

/-- In prime modulus q = n+1 the value is q n². -/
theorem one_short_prime (n : ℕ) (hp : (n+1).Prime) :
    weightedSum n (n+1) = (n+1 : ℂ)*(n:ℂ)^2 := by
  rw [one_short, gcd_row_prime hp]
  push_cast
  ring

private theorem twice_sum_successors (n : ℕ) :
    2 * (∑ h ∈ range n, ((h:ℝ)+1)) = (n:ℝ)*((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linarith only [ih]

/-- Every modulus satisfies the cubic lower bound q²(q−1)/2 at D=q−1. -/
theorem lower_one_short (n : ℕ) :
    (n+1:ℝ)^2 * n / 2 ≤ ‖weightedSum n (n+1)‖ := by
  let T : ℝ := ∑ h ∈ range (n+1), (Nat.gcd (h+1) (n+1) : ℝ)
  have hb : T ≤ ∑ h ∈ range (n+1), ((h:ℝ)+1) := by
    apply sum_le_sum
    intro h _
    exact_mod_cast Nat.gcd_le_left (n+1) (Nat.zero_lt_succ h)
  have hT : 2*T ≤ (n+1:ℝ)*(n+1+1) := by
    have hh := twice_sum_successors (n+1)
    push_cast at hh
    linarith
  have hvalue : weightedSum n (n+1) = (((n+1:ℝ)^3 - (n+1:ℝ)*T : ℝ) : ℂ) := by
    rw [one_short]
    push_cast [T]
    rfl
  rw [hvalue, Complex.norm_real]
  apply le_trans _ (le_abs_self _)
  nlinarith [mul_le_mul_of_nonneg_left hT (show (0:ℝ) ≤ n+1 by positivity)]



/-- Along square moduli, the cubic diagonal values violate every proposed constant at ε = 1/2. -/
theorem cubic_violates (C : ℝ) (B : ℕ) : ∃ q : ℕ, B < q ∧ 0 < q ∧
    C * ((q : ℝ) ^ (2 + (1 / 2 : ℝ)) + (q : ℝ)^2) < (q : ℝ)^3 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 * |C|) ((B : ℝ) + 1))
  have hC : 2 * |C| < (m : ℝ) := (le_max_left ..).trans_lt hm
  have hB : (B : ℝ) + 1 < (m : ℝ) := (le_max_right ..).trans_lt hm
  have hmB : B + 1 < m := by exact_mod_cast hB
  have hm1 : 1 ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have hm0 : 0 < (m : ℝ) := by linarith
  have hmNat : 0 < m := by omega
  refine ⟨m^2, by nlinarith [Nat.one_le_pow 2 m (by omega : 0 < m)], pow_pos hmNat 2, ?_⟩
  push_cast
  rw [← Real.rpow_natCast_mul hm0.le 2 (2 + 1 / 2 : ℝ)]
  norm_num
  have h45 : (m:ℝ)^4 ≤ (m:ℝ)^5 := by
    calc
      (m:ℝ)^4 = (m:ℝ)^4 * 1 := by ring
      _ ≤ (m:ℝ)^4 * m := mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = _ := by ring
  have scale := mul_lt_mul_of_pos_right hC (by positivity : 0 < (m:ℝ)^5)
  calc
    C * ((m:ℝ)^5 + ((m:ℝ)^2)^2) ≤ |C| * ((m:ℝ)^5 + ((m:ℝ)^2)^2) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C| * (2 * (m:ℝ)^5) := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    _ < ((m:ℝ)^2)^3 := by linarith only [scale]


#print axioms one_short
#print axioms one_short_prime
#print axioms lower_one_short
#print axioms cubic_violates
end GcdFourier
