import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace OMA.A262880CompleteCubic

open AddChar Finset

private theorem cube_bijective {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2) :
    Function.Bijective (fun x : ZMod p => x ^ 3) := by
  have hp₀ : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  let k := 2 * (p / 3) + 1
  have hexp : 3 * k = (p - 1) * 2 + 1 := by dsimp [k]; omega
  have hroot (x : ZMod p) : (x ^ 3) ^ k = x := by
    rw [← pow_mul, hexp, pow_succ, pow_mul]
    by_cases hx : x = 0
    · simp [hx]
    · simp [ZMod.pow_card_sub_one_eq_one hx]
  have hcub (x : ZMod p) : (x ^ k) ^ 3 = x := by
    rw [← pow_mul, Nat.mul_comm k 3, pow_mul]
    exact hroot x
  exact ⟨fun x y h => by simpa only [hroot] using congrArg (fun t : ZMod p => t ^ k) h,
    fun x => ⟨x ^ k, hcub x⟩⟩

/-- The complete cubic sum vanishes at every nonzero frequency modulo a
prime congruent to 2 modulo 3. This covers the full period, rather than the
short cubic sum in the statement of H2. -/
theorem complete_cubic_sum_eq_zero {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    (a : ZMod p) (ha : a ≠ 0) :
    ∑ x : ZMod p, ZMod.stdAddChar (x ^ 3 * a) = 0 := by
  calc
    _ = ∑ y : ZMod p, ZMod.stdAddChar (y * a) :=
      Fintype.sum_bijective (fun x : ZMod p => x ^ 3) (cube_bijective hp)
        _ _ (fun _ => rfl)
    _ = 0 := by
      simpa only [mulShift_apply, mul_comm] using
        sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ha)

/-- At an exact rational frequency of denominator `p ≡ 2 mod 3`, every
complete block in the truncated cubic sum cancels. The remainder contains
fewer than `p` terms, independently of the cutoff `L`. -/
theorem truncated_cubic_sum_norm_le_remainder {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    (a : ZMod p) (ha : a ≠ 0) (L : ℕ) :
    ‖∑ x ∈ Finset.range L, ZMod.stdAddChar ((x : ZMod p) ^ 3 * a)‖ ≤ ((L % p : ℕ) : ℝ) := by
  let f := fun x : ℕ => ZMod.stdAddChar ((x : ZMod p) ^ 3 * a)
  have fperiod (k x : ℕ) : f (k * p + x) = f x := by
    simp [f, Nat.cast_add, Nat.cast_mul]
  have hcycle : ∑ x ∈ Finset.range p, f x = 0 := by
    let map := fun i : Fin p => (i.val : ZMod p)
    have hmap : Function.Bijective map := by
      constructor
      · intro i j h
        apply Fin.ext
        simpa only [map, ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using
          congrArg ZMod.val h
      · intro j
        exact ⟨⟨j.val, ZMod.val_lt j⟩, ZMod.natCast_zmod_val j⟩
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ x : ZMod p, ZMod.stdAddChar (x ^ 3 * a) :=
        Fintype.sum_bijective map hmap _ _ fun _ => rfl
      _ = 0 := complete_cubic_sum_eq_zero hp a ha
  have hblocks (k : ℕ) : ∑ x ∈ Finset.range (k * p), f x = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      simpa only [fperiod] using hcycle
  have hsum : (∑ x ∈ Finset.range L, f x) = ∑ x ∈ Finset.range (L % p), f x := by
    calc
      _ = ∑ x ∈ Finset.range (L / p * p + L % p), f x := by
        congr 2
        simpa [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div L p).symm
      _ = _ := by
        rw [Finset.sum_range_add, hblocks, zero_add]
        simp only [fperiod]
  change ‖∑ x ∈ Finset.range L, f x‖ ≤ _
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  simp only [f, ZMod.stdAddChar_apply, Circle.norm_coe, sum_const, card_range, nsmul_eq_mul, mul_one, le_refl]

private theorem sum_by_parts (f g : ℕ → ℂ) (L : ℕ) :
    (∑ x ∈ range (L + 1), f x * g x) =
      (∑ x ∈ range (L + 1), f x) * g L +
        ∑ i ∈ range L, (∑ x ∈ range (i + 1), f x) * (g i - g (i + 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ (f := fun i => f i * g i), ih,
      sum_range_succ (f := fun i => (∑ x ∈ range (i + 1), f x) * (g i - g (i + 1))),
      sum_range_succ (f := f) (n := L + 1)]
    ring

/-- The cancellation for primes congruent to 2 mod 3 persists for a
weighted truncated sum, with the bound depending on the variation
of the weights and not directly on the number of terms. -/
theorem weighted_cubic_sum_norm_le_variation {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    (a : ZMod p) (ha : a ≠ 0) (g : ℕ → ℂ) (L : ℕ) :
    ‖∑ x ∈ range (L + 1), ZMod.stdAddChar ((x : ZMod p) ^ 3 * a) * g x‖ ≤
      (p : ℝ) * (‖g L‖ + ∑ i ∈ range L, ‖g i - g (i + 1)‖) := by
  let f := fun x : ℕ => ZMod.stdAddChar ((x : ZMod p) ^ 3 * a)
  have hprefix (j : ℕ) : ‖∑ x ∈ range j, f x‖ ≤ (p : ℝ) :=
    (truncated_cubic_sum_norm_le_remainder hp a ha j).trans
      (by exact_mod_cast (Nat.mod_lt j (Fact.out : p.Prime).pos).le)
  change ‖∑ x ∈ range (L + 1), f x * g x‖ ≤ _
  rw [sum_by_parts]
  calc
    _ ≤ ‖(∑ x ∈ range (L + 1), f x) * g L‖ +
        ‖∑ i ∈ range L, (∑ x ∈ range (i + 1), f x) * (g i - g (i + 1))‖ := norm_add_le _ _
    _ ≤ (p : ℝ) * ‖g L‖ + ∑ i ∈ range L, (p : ℝ) * ‖g i - g (i + 1)‖ := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hprefix _) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hprefix _) (norm_nonneg _)
    _ = _ := by rw [mul_add, mul_sum]

private theorem exp_phase_dist_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hf : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hf, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := Real.abs_sin_le_abs (x := (x - y) / 2)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith

/-- A quantitative estimate for the incomplete cubic sum at an angular
offset `δ` from a rational frequency of prime denominator `p ≡ 2 mod 3`. -/
theorem perturbed_cubic_sum_norm_le {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    (a : ZMod p) (ha : a ≠ 0) (δ : ℝ) (L : ℕ) :
    ‖∑ x ∈ range (L + 1), ZMod.stdAddChar ((x : ZMod p) ^ 3 * a) *
        Complex.exp (((δ * (x : ℝ) ^ 3 : ℝ) : ℂ) * Complex.I)‖ ≤
      (p : ℝ) * (1 + |δ| * (L : ℝ) ^ 3) := by
  let g := fun x : ℕ => Complex.exp (((δ * (x : ℝ) ^ 3 : ℝ) : ℂ) * Complex.I)
  change ‖∑ x ∈ range (L + 1), ZMod.stdAddChar ((x : ZMod p) ^ 3 * a) * g x‖ ≤ _
  refine (weighted_cubic_sum_norm_le_variation hp a ha g L).trans ?_
  have hnorm : ‖g L‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [hnorm]
  gcongr
  calc
    _ ≤ ∑ i ∈ range L, |δ| * (((i + 1 : ℕ) : ℝ) ^ 3 - (i : ℝ) ^ 3) := by
      apply sum_le_sum
      intro i _
      refine (exp_phase_dist_le _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonpos (sub_nonpos.mpr ?_), neg_sub]
      gcongr
      exact_mod_cast (Nat.le_succ i)
    _ = _ := by rw [← mul_sum, sum_range_sub (fun i : ℕ => (i : ℝ) ^ 3)]; simp

/-- For a periodic bounded sequence, replacing the periodic factor by
its complete-period mean costs at most the period length times the
variation of the other factor, up to the explicit factor two. This also
applies when the complete sum at a general denominator does not vanish. -/
theorem periodic_weighted_approximation {q : ℕ} (hq : 0 < q)
    (f g : ℕ → ℂ) (μ : ℂ) (L : ℕ)
    (hper : ∀ x, f (x+q) = f x) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hμ : ‖μ‖ ≤ 1) (hmean : (∑ x ∈ range q, f x) = (q : ℂ)*μ) :
    ‖(∑ x ∈ range (L+1), f x * g x) - μ*(∑ x ∈ range (L+1), g x)‖ ≤
      (2 * q : ℝ) * (‖g L‖ + ∑ x ∈ range L, ‖g x - g (x+1)‖) := by
  let F := fun x => f x - μ
  have hF (x : ℕ) : ‖F x‖ ≤ (2 : ℝ) :=
    (norm_sub_le _ _).trans (by have h := hf x; linarith)
  have hrepeat (k x : ℕ) : F (k*q+x) = F x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, show k*q+q+x = (k*q+x)+q by omega]
      change f (k*q+x+q) - μ = F x
      rw [hper]
      exact ih
  have hcycle : (∑ x ∈ range q, F x) = 0 := by
    simp [F, sum_sub_distrib, hmean, nsmul_eq_mul]
  have hblocks (k : ℕ) : (∑ x ∈ range (k*q), F x) = 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, sum_range_add, ih, zero_add]; simpa only [hrepeat] using hcycle
  have hprefix (j : ℕ) : ‖∑ x ∈ range j, F x‖ ≤ (2*q : ℝ) := by
    have hj : j / q * q + j % q = j := by simpa [mul_comm, add_comm] using Nat.mod_add_div j q
    conv_lhs => rw [← hj]
    rw [sum_range_add, hblocks, zero_add]
    simp only [hrepeat]
    calc
      _ ≤ ∑ x ∈ range (j%q), ‖F x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ range (j%q), (2 : ℝ) := sum_le_sum fun x _ => hF x
      _ = ((j%q : ℕ) : ℝ)*2 := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        have hh : ((j%q : ℕ) : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt j hq).le
        linarith
  have hrew :
      (∑ x ∈ range (L+1), f x * g x) - μ*(∑ x ∈ range (L+1), g x) =
        ∑ x ∈ range (L+1), F x * g x := by
    simp only [F, sub_mul, sum_sub_distrib, mul_sum]
  rw [hrew, sum_by_parts]
  calc
    _ ≤ ‖(∑ x ∈ range (L+1), F x) * g L‖ +
        ‖∑ x ∈ range L, (∑ y ∈ range (x+1), F y) * (g x - g (x+1))‖ := norm_add_le _ _
    _ ≤ (2*q : ℝ)*‖g L‖ + ∑ x ∈ range L, (2*q : ℝ)*‖g x - g (x+1)‖ := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hprefix _) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hprefix _) (norm_nonneg _)
    _ = _ := by rw [mul_add, mul_sum]

#print axioms periodic_weighted_approximation
#print axioms perturbed_cubic_sum_norm_le
#print axioms weighted_cubic_sum_norm_le_variation
#print axioms truncated_cubic_sum_norm_le_remainder
#print axioms complete_cubic_sum_eq_zero

end OMA.A262880CompleteCubic
