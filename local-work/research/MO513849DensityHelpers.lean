import Mathlib
open scoped BigOperators
namespace PaletteRamsey
private abbrev weight (k i : ℕ) := k.choose i * 2^(k-i)

private lemma weight_step {k i : ℕ} (hi : i < k) :
    2*(i+1)*weight k (i+1) = (k-i)*weight k i := by
  unfold weight
  have hp : 2^(k-i) = 2^(k-(i+1)) * 2 := by
    conv_lhs => rw [show k-i = (k-(i+1))+1 by omega, pow_succ]
  rw [hp]
  linear_combination (2*2^(k-(i+1))) * Nat.choose_succ_right_eq k i

/-- A uniform finite concentration bound. Near a mode there are at least r
consecutive layers with at least half the maximal weight. -/
theorem layer_concentration {k r : ℕ} (hr : 0 < r) (hk : 36*(r+1)^2 ≤ k) (i : ℕ) :
    r * (k.choose i * 2^(k-i)) ≤ 2 * 3^k := by
  obtain ⟨t,ht,hm⟩ := Finset.exists_max_image (Finset.range (k+1)) (weight k) (by simp)
  have ht' : t ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have hmax (a : ℕ) (ha : a ≤ k) := hm a (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))
  have hmode : 3*t ≤ k+1 := by
    cases t with
    | zero => simp
    | succ l =>
      have hl : l < k := by omega
      have hpos : 0 < weight k (l+1) := Nat.mul_pos (Nat.choose_pos ht') (by positivity)
      have he := weight_step hl
      have hb := Nat.mul_le_mul_left (k-l) (hmax l hl.le)
      have h : 2*(l+1) ≤ k-l := (Nat.le_of_mul_le_mul_right (he.trans_le hb) hpos)
      omega
  have hrk : 10*r+10 ≤ k := by nlinarith
  have endFits : t+r ≤ k := by omega
  have slow (s : ℕ) (hs : s < r) :
      (2*r) * weight k (t+s) ≤ (2*r) * weight k (t+s+1) + weight k t := by
    let a := t+s
    have ha : a < k := by dsimp [a]; omega
    have ha3 : 3*a ≤ k + 1 + 3*r := by dsimp [a]; omega
    have coeff : (2*r-1)*(2*(a+1)) ≤ (2*r)*(k-a) := by
      have e := Nat.sub_add_cancel (show 1 ≤ 2*r by omega)
      have ea := Nat.sub_add_cancel ha.le
      nlinarith [Nat.mul_le_mul_left (6*r-2) ha3,
        Nat.sub_add_cancel (show 2 ≤ 6*r by omega),
        congrArg (fun b : ℕ => b*(a+1)) e,
        congrArg (fun b : ℕ => 2*r*b) ea,
        congrArg (fun b : ℕ => b*(k+1+3*r)) (Nat.sub_add_cancel (show 2 ≤ 6*r by omega)),
        congrArg (fun b : ℕ => b*(3*a)) (Nat.sub_add_cancel (show 2 ≤ 6*r by omega))]
    have step : (2*r-1) * weight k a ≤ 2*r * weight k (a+1) := by
      apply Nat.le_of_mul_le_mul_left (a := 2*(a+1)) _ (by positivity)
      calc
        _ = ((2*r-1)*(2*(a+1))) * weight k a := by ring
        _ ≤ (2*r) * ((k-a)*weight k a) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ coeff
        _ = _ := by rw [← weight_step ha]; ring
    have hm' := hmax a ha.le
    have e := congrArg (fun b : ℕ => b * weight k a) (Nat.sub_add_cancel (show 1 ≤ 2*r by omega))
    dsimp only at e
    change 2*r*weight k a ≤ 2*r*weight k (a+1) + weight k t
    nlinarith
  have loss (s : ℕ) (hs : s ≤ r) : (2*r)*weight k t ≤ (2*r)*weight k (t+s) + s * weight k t := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hh := slow s (by omega)
      have hi := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have half (s : ℕ) (hs : s < r) : weight k t ≤ 2 * weight k (t+s) := by
    have h := loss s hs.le
    have hh := Nat.mul_le_mul_right (weight k t) hs.le
    apply Nat.le_of_mul_le_mul_left (a := r) _ hr
    nlinarith
  have total : ∑ a ∈ Finset.range (k+1), weight k a = 3^k := by
    simpa [weight, mul_comm] using (add_pow (1 : ℕ) 2 k).symm
  have sumle : ∑ s ∈ Finset.range r, weight k (t+s) ≤ 3^k := by
    have hp := Finset.sum_range_add (weight k) t r
    have hsub := Finset.sum_le_sum_of_subset (f := weight k) (Finset.range_mono (show t+r ≤ k+1 by omega))
    rw [total] at hsub
    omega
  have hsum := Finset.sum_le_sum (s := Finset.range r)
    (fun s hs => half s (Finset.mem_range.mp hs))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  by_cases hi : i ≤ k
  · exact (Nat.mul_le_mul_left r (hmax i hi)).trans (hsum.trans (Nat.mul_le_mul_left _ sumle))
  · simp [Nat.choose_eq_zero_of_lt (by omega : k < i)]


end PaletteRamsey
