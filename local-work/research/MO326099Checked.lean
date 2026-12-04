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

theorem short_kernel (n h : ℕ) (hh : h < n + 1) :
    (∑ d ∈ Finset.range n,
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ))) ^
        ((d + 1) * (h + 1))) = (if h = n then (n + 1 : ℂ) else 0) - 1 := by
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (n + 1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hfull : (∑ d ∈ Finset.range (n + 1), (ζ ^ (h + 1)) ^ d) =
      if h = n then (n + 1 : ℂ) else 0 := by
    by_cases heq : h = n
    · subst h
      simp [hζ.pow_eq_one]
    · have hne : ζ ^ (h + 1) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      have hperiod : (ζ ^ (h + 1)) ^ (n + 1) = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      simp [heq, geom_sum_eq hne, hperiod]
  change (∑ d ∈ Finset.range n, ζ ^ ((d + 1) * (h + 1))) = _
  have term (d : ℕ) : ζ ^ ((d + 1) * (h + 1)) = (ζ ^ (h + 1)) ^ (d + 1) := by
    rw [Nat.mul_comm, pow_mul]
  simp_rw [term]
  apply eq_sub_iff_add_eq.mpr
  rw [← hfull, Finset.sum_range_succ']
  simp



theorem boundary_weights (n : ℕ) (w : ℕ → ℕ → ℂ) :
    (∑ h ∈ range (n + 1), ∑ j ∈ range (n + 1), w h j *
      ((if h = n then (n + 1 : ℂ) else 0) - 1) *
      ((if j = n then (n + 1 : ℂ) else 0) - 1)) =
      (n + 1 : ℂ)^2 * w n n - (n + 1 : ℂ) * (∑ j ∈ range (n + 1), w n j)
      - (n + 1 : ℂ) * (∑ h ∈ range (n + 1), w h n)
      + ∑ h ∈ range (n + 1), ∑ j ∈ range (n + 1), w h j := by
  let Q : ℂ := n + 1
  let K (i : ℕ) : ℂ := (if i = n then Q else 0) - 1
  have contract (f : ℕ → ℂ) :
      (∑ i ∈ range (n + 1), f i * K i) = Q * f n - ∑ i ∈ range (n + 1), f i := by
    simp [K, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_comm]
  change (∑ h ∈ range (n + 1), ∑ j ∈ range (n + 1), w h j * K h * K j) = _
  calc
    _ = ∑ h ∈ range (n + 1),
          (Q * w h n - ∑ j ∈ range (n + 1), w h j) * K h := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [contract (fun j => w h j * K h), sub_mul, Finset.sum_mul]
      ring
    _ = Q * (Q * w n n - ∑ j ∈ range (n + 1), w n j)
          - ∑ h ∈ range (n + 1), (Q * w h n - ∑ j ∈ range (n + 1), w h j) :=
      contract _
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [Q]
      ring



theorem gcd_row (q k : ℕ) :
    (∑ h ∈ Finset.range q, (Nat.gcd (k + (h+1)) q : ℂ)) =
      ∑ h ∈ Finset.range q, (Nat.gcd (h+1) q : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let f (h : ℕ) : ℂ := Nat.gcd (k + (h + 1)) q
    have ends : f q = f 0 := by
      simp [f, show k + (q + 1) = (k + 1) + q by omega]
    have shift : (∑ h ∈ Finset.range q, f (h + 1)) = ∑ h ∈ Finset.range q, f h := by
      apply add_right_cancel (b := f 0)
      rw [← Finset.sum_range_succ', Finset.sum_range_succ, ends]
    apply Eq.trans _ ih
    simpa only [f, Nat.succ_add, Nat.add_succ] using shift

theorem gcd_row_prime {q : ℕ} (hq : q.Prime) :
    (∑ h ∈ Finset.range q, (Nat.gcd (h+1) q : ℂ)) = 2*(q:ℂ)-1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  rw [Finset.sum_range_succ]
  have small : (∑ h ∈ Finset.range n, (Nat.gcd (h+1) (n+1) : ℂ)) =
      ∑ _ ∈ Finset.range n, (1 : ℂ) := by
    apply Finset.sum_congr rfl
    intro h hh
    have hlt := Finset.mem_range.mp hh
    have hcop := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos h)
      (show h + 1 < n + 1 by omega))).symm
    simp [hcop.gcd_eq_one]
  rw [small]
  simp
  ring

theorem gcd_row_le (q : ℕ) :
    (∑ h ∈ Finset.range q, Nat.gcd (h+1) q) ≤ q * (q+1) / 2 := by
  calc
    _ ≤ ∑ h ∈ Finset.range q, (h+1) := Finset.sum_le_sum fun h _ =>
      Nat.gcd_le_left q (Nat.succ_pos h)
    _ = _ := by
      have hs := (Finset.sum_range_succ' (fun h : ℕ => h) q).symm
      simpa [Finset.sum_range_id, Nat.mul_comm] using hs



theorem gcd_sum_divisors {q : ℕ} (hq : 0 < q) :
    (∑ h ∈ range q, Nat.gcd (h+1) q) = ∑ d ∈ q.divisors, d * Nat.totient (q/d) := by
  have shift : (∑ h ∈ range q, q.gcd (h+1)) = ∑ h ∈ range q, q.gcd h := by
    apply add_right_cancel (b := q.gcd 0)
    rw [← sum_range_succ' (Nat.gcd q), sum_range_succ]
    simp
  have divides (h : ℕ) (_ : h ∈ range q) : q.gcd h ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q h, hq.ne'⟩
  calc
    _ = ∑ h ∈ range q, q.gcd (h+1) := sum_congr rfl fun h _ => Nat.gcd_comm _ _
    _ = ∑ h ∈ range q, q.gcd h := shift
    _ = ∑ d ∈ q.divisors, ∑ _h ∈ range q with q.gcd _h = d, d :=
      (sum_fiberwise_of_maps_to' divides (fun d : ℕ => d)).symm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
      simp [Nat.mul_comm]

theorem gcd_sum_le_tau {q : ℕ} (hq : 0 < q) :
    (∑ h ∈ range q, Nat.gcd (h+1) q) ≤ q * q.divisors.card := by
  rw [gcd_sum_divisors hq]
  calc
    _ ≤ ∑ _d ∈ q.divisors, q := by
      apply sum_le_sum
      intro d hd
      exact (Nat.mul_le_mul_left d (Nat.totient_le _)).trans_eq
        (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
    _ = _ := by simp [Nat.mul_comm]


theorem card_divisors_le_twice_sqrt (q : ℕ) : q.divisors.card ≤ 2 * q.sqrt := by
  let small := Icc 1 q.sqrt
  have cover : q.divisors ⊆ small ∪ small.image (fun k => q / k) := by
    intro d hd
    obtain ⟨k, hq⟩ := Nat.dvd_of_mem_divisors hd
    have hk : 0 < k := Nat.pos_of_ne_zero fun h => Nat.ne_zero_of_mem_divisors hd (by simp [hq, h])
    rcases Nat.le_sqrt_of_eq_mul hq with hdsmall | hksmall
    · exact mem_union_left _ (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hdsmall⟩)
    · apply mem_union_right
      exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, hksmall⟩, hq ▸ Nat.mul_div_cancel d hk⟩
  calc
    _ ≤ (small ∪ small.image (fun k => q / k)).card := card_le_card cover
    _ ≤ small.card + (small.image (fun k => q / k)).card := card_union_le _ _
    _ ≤ small.card + small.card := Nat.add_le_add_left card_image_le _
    _ = _ := by simp [small, two_mul]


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
      ring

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


/-- The proposed bound fails even with D=q−1 and with q arbitrarily large. -/
theorem no_bound_one_short (C : ℝ) (hC : 0 ≤ C) (B : ℕ) : ∃ n : ℕ, B < n ∧
    C * ((n+1 : ℝ)^(2+(1/2 : ℝ)) + (n:ℝ)^2) < ‖weightedSum n (n+1)‖ := by
  obtain ⟨q, hB, hq, hbig⟩ := cubic_violates (4*C) (B+1)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  push_cast at hbig
  refine ⟨n, by omega, ?_⟩
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hsmall : C * ((n+1:ℝ)^(2+(1/2:ℝ)) + (n:ℝ)^2) ≤
      C * ((n+1:ℝ)^(2+(1/2:ℝ)) + (n+1:ℝ)^2) := by
    apply mul_le_mul_of_nonneg_left _ hC
    nlinarith
  have hlb := lower_one_short n
  have hcub : (n+1:ℝ)^3 ≤ 4*((n+1:ℝ)^2*n/2) := by
    nlinarith [mul_nonneg (sq_nonneg ((n:ℝ)+1)) (sub_nonneg.mpr hn)]
  linarith only [hsmall,hbig,hlb,hcub]

theorem disproof_on_restricted_range : ¬ (type_of% @OMA.S_mo_326099.main) := by
  intro H
  obtain ⟨C,hC,uniform⟩ := H (1/2) (by norm_num)
  obtain ⟨n,hn,fail⟩ := no_bound_one_short C hC.le 0
  have bound := uniform n (n+1) hn (Nat.zero_lt_succ _)
  push_cast at bound
  exact (not_lt_of_ge bound) fail


open Filter

/-- The normalized size tends to one through all moduli, including composites. -/
theorem normalized_one_short :
    Tendsto (fun n : ℕ => ‖weightedSum n (n+1)‖ / (n+1 : ℝ)^3) atTop (nhds 1) := by
  let T (n : ℕ) := ∑ h ∈ range (n+1), Nat.gcd (h+1) (n+1)
  have norm_eq (n : ℕ) : ‖weightedSum n (n+1)‖ / (n+1:ℝ)^3 =
      1 - (T n : ℝ)/(n+1:ℝ)^2 := by
    have hT : T n ≤ (n+1)^2 := calc
      _ ≤ ∑ _ ∈ range (n+1), (n+1) := sum_le_sum fun h _ =>
        Nat.gcd_le_right (h+1) (Nat.succ_pos n)
      _ = _ := by simp [pow_two]
    have hh : (T n : ℝ) ≤ (n+1:ℝ)^2 := by exact_mod_cast hT
    have h : weightedSum n (n+1) = (((n+1:ℝ)^3 - (n+1:ℝ) * (T n:ℝ) : ℝ) : ℂ) := by
      rw [one_short]
      push_cast [T]
      rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (n+1:ℝ) by positivity)])]
    field_simp
  have hlimNat : Tendsto (fun n : ℕ => (n+1).sqrt) atTop atTop := by
    refine tendsto_atTop.mpr fun k => eventually_atTop.mpr ⟨k^2, ?_⟩
    intro n hn
    exact Nat.le_sqrt'.mpr (by omega)
  have small (n : ℕ) : (T n:ℝ)/(n+1:ℝ)^2 ≤ 2/((n+1).sqrt:ℝ) := by
    have hq : 0 < n+1 := Nat.succ_pos _
    have hs : 0 < (n+1).sqrt := Nat.sqrt_pos.mpr hq
    have ht := (gcd_sum_le_tau hq).trans
      (Nat.mul_le_mul_left (n+1) (card_divisors_le_twice_sqrt (n+1)))
    have hprod : T n * (n+1).sqrt ≤ 2*(n+1)^2 := calc
      _ ≤ ((n+1)*(2*(n+1).sqrt))*(n+1).sqrt := Nat.mul_le_mul_right _ ht
      _ = (2*(n+1))*((n+1).sqrt^2) := by ring
      _ ≤ (2*(n+1))*(n+1) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
      _ = _ := by ring
    apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hs)).mpr
    exact_mod_cast hprod
  have zero : Tendsto (fun n : ℕ => (T n:ℝ)/(n+1:ℝ)^2) atTop (nhds 0) := by
    exact squeeze_zero (fun n => by positivity) small ((tendsto_const_div_atTop_nhds_zero_nat 2).comp hlimNat)
  simp_rw [norm_eq]
  simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).sub zero

#print axioms one_short
#print axioms one_short_prime
#print axioms lower_one_short
#print axioms normalized_one_short
#print axioms gcd_sum_divisors
#print axioms cubic_violates
#print axioms disproof_on_restricted_range
#print axioms no_bound_one_short
end GcdFourier
