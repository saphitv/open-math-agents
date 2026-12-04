import FormalConjecturesForMathlib.NumberTheory.PolygonalNumber
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.NatAbs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

-- The Fourier definitions below are copied from the merged R3 reduction by @perturbedmuffin.

/-!
Complete the triangular square to test solubility at prime powers. For the
global count, restrict each summand to at most n and use modulus 4*n+1,
so a congruent sum is an exact sum. The expected order of the count is
sqrt(n), from one square-root range and three cube-root ranges divided
by the length of the interval. The Fourier sums here are unnormalized,
so the anticipated major contribution includes the modulus.
-/

namespace OMA.R_OeisA262880_conjecture_1_R3

open Finset AddChar

private def indices (n : ℕ) (f : ℕ → ℕ) (start : ℕ) : Finset ℕ :=
  (Icc start n).filter fun x => f x ≤ n

private noncomputable def exponentialSum (n : ℕ) (f : ℕ → ℕ) (start : ℕ)
    (j : ZMod (4 * n + 1)) : ℂ :=
  ∑ x ∈ indices n f start, ZMod.stdAddChar ((f x : ZMod (4 * n + 1)) * j)

private noncomputable def coefficient (bc : ℕ × ℕ) (n : ℕ) (j : ZMod (4 * n + 1)) : ℂ :=
  exponentialSum n Nat.triangular 1 j *
  exponentialSum n (fun x => x ^ 3) 0 j *
  exponentialSum n (fun y => bc.1 * y ^ 3) 0 j *
  exponentialSum n (fun z => bc.2 * z ^ 3) 0 j *
  ZMod.stdAddChar (-((n : ZMod (4 * n + 1)) * j))

private noncomputable def major (n : ℕ) : Finset (ZMod (4 * n + 1)) := by
  classical
  exact univ.filter fun j =>
    ∃ q ∈ Icc 1 (Nat.log 2 n), ∃ a ∈ range (q + 1),
      Int.natAbs (((j.val * q : ℕ) : ℤ) - ((a * (4 * n + 1) : ℕ) : ℤ)) * n ≤
        Nat.log 2 n * (4 * n + 1)

private noncomputable def majorContribution (bc : ℕ × ℕ) (n : ℕ) : ℝ :=
  (∑ j ∈ major n, coefficient bc n j).re

private noncomputable def minorContribution (bc : ℕ × ℕ) (n : ℕ) : ℝ :=
  (∑ j ∈ (major n)ᶜ, coefficient bc n j).re

/-- The minor frequencies cannot cancel more than a uniform fraction of
the major contribution. -/
def H3 (pairs : Finset (ℕ × ℕ)) : Prop := ∃ C : ℕ, ∀ bc ∈ pairs, ∀ n : ℕ, 60 < n →
  -(C : ℝ) * majorContribution bc n ≤ ((C : ℝ) + 1) * minorContribution bc n

/-- Integer representation count with exactly the bounds used by the Fourier sums. -/
def representationCount (bc : ℕ × ℕ) (n : ℕ) : ℕ :=
  ∑ w ∈ indices n Nat.triangular 1,
  ∑ x ∈ indices n (fun x => x ^ 3) 0,
  ∑ y ∈ indices n (fun y => bc.1 * y ^ 3) 0,
  ∑ z ∈ indices n (fun z => bc.2 * z ^ 3) 0,
    if n = Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3 then 1 else 0

theorem coefficient_count (bc : ℕ × ℕ) (n : ℕ) :
    ∑ j : ZMod (4 * n + 1), coefficient bc n j =
      (4 * (n : ℂ) + 1) * (representationCount bc n : ℂ) := by
  let t := fun w x y z : ℕ =>
    ((Nat.triangular w : ZMod (4 * n + 1)) + (x ^ 3 : ℕ) +
      (bc.1 * y ^ 3 : ℕ) + (bc.2 * z ^ 3 : ℕ) - n)
  have hexpand (j : ZMod (4 * n + 1)) :
      coefficient bc n j =
        ∑ w ∈ indices n Nat.triangular 1,
        ∑ x ∈ indices n (fun x => x ^ 3) 0,
        ∑ y ∈ indices n (fun y => bc.1 * y ^ 3) 0,
        ∑ z ∈ indices n (fun z => bc.2 * z ^ 3) 0,
          ZMod.stdAddChar (t w x y z * j) := by
    unfold coefficient exponentialSum
    simp only [sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum (s := indices n (fun x => x ^ 3) 0)]
    simp only [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum (s := indices n (fun y => bc.1 * y ^ 3) 0)]
    simp only [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum (s := indices n (fun z => bc.2 * z ^ 3) 0)]
    simp only [sum_mul]
    refine sum_congr rfl fun z _ => ?_
    dsimp [t]
    rw [sub_mul, sub_eq_add_neg, add_mul, add_mul, add_mul]
    simp only [map_add_eq_mul]
  simp only [hexpand, representationCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  have ht : t w x y z = 0 ↔ n = Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3 := by
    constructor
    · intro ht
      have hw' := (mem_filter.mp hw).2
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      have hz' := (mem_filter.mp hz).2
      change x ^ 3 ≤ n at hx'
      change bc.1 * y ^ 3 ≤ n at hy'
      change bc.2 * z ^ 3 ≤ n at hz'
      have hs : ((Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3 : ℕ) :
          ZMod (4 * n + 1)) = (n : ZMod (4 * n + 1)) := by
        simpa only [Nat.cast_add] using sub_eq_zero.mp ht
      have he := congrArg ZMod.val hs
      rw [ZMod.val_natCast_of_lt (show Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 +
        bc.2 * z ^ 3 < 4 * n + 1 by omega),
        ZMod.val_natCast_of_lt (show n < 4 * n + 1 by omega)] at he
      exact he.symm
    · intro he
      dsimp [t]
      apply sub_eq_zero.mpr
      simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a : ZMod (4 * n + 1))) he.symm
  by_cases h : n = Nat.triangular w + x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3
  · simp [ht.mpr h, h, ZMod.card]
  · rw [if_neg h, mul_zero]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (4 * n + 1) (mt ht.mp h))

theorem major_add_minor_eq_count (bc : ℕ × ℕ) (n : ℕ) :
    majorContribution bc n + minorContribution bc n =
      (4 * (n : ℝ) + 1) * (representationCount bc n : ℝ) := by
  have h := congrArg Complex.re (coefficient_count bc n)
  rw [← Finset.sum_compl_add_sum (s := major n) (coefficient bc n), Complex.add_re] at h
  simpa [majorContribution, minorContribution, Complex.mul_re, add_comm] using h

/-- H3 asks for a uniform upper bound on the major sum relative to the true count. -/
theorem H3_iff_major_le_count (pairs : Finset (ℕ × ℕ)) : H3 pairs ↔
    ∃ C : ℕ, ∀ bc ∈ pairs,
    ∀ n : ℕ, 60 < n → majorContribution bc n ≤
      ((C : ℝ) + 1) * ((4 * (n : ℝ) + 1) * (representationCount bc n : ℝ)) := by
  unfold H3
  constructor
  · rintro ⟨C, h⟩
    refine ⟨C, fun bc hbc n hn => ?_⟩
    rw [← major_add_minor_eq_count]
    nlinarith [h bc hbc n hn]
  · rintro ⟨C, h⟩
    refine ⟨C, fun bc hbc n hn => ?_⟩
    specialize h bc hbc n hn
    rw [← major_add_minor_eq_count] at h
    nlinarith

#print axioms H3_iff_major_le_count

private theorem coefficient_zero_re (bc : ℕ × ℕ) (n : ℕ) :
    (coefficient bc n 0).re =
      ((indices n Nat.triangular 1).card : ℝ) *
      ((indices n (fun x => x ^ 3) 0).card : ℝ) *
      ((indices n (fun y => bc.1 * y ^ 3) 0).card : ℝ) *
      ((indices n (fun z => bc.2 * z ^ 3) 0).card : ℝ) := by
  simp [coefficient, exponentialSum, Complex.mul_re, Complex.mul_im]


private theorem norm_char_eq_one {M : ℕ} [NeZero M] (j : ZMod M) :
    ‖ZMod.stdAddChar j‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private theorem norm_exponentialSum_le_card (n : ℕ) (f : ℕ → ℕ) (start : ℕ)
    (j : ZMod (4 * n + 1)) :
    ‖exponentialSum n f start j‖ ≤ ((indices n f start).card : ℝ) := by
  unfold exponentialSum
  exact (norm_sum_le _ _).trans (by simp only [norm_char_eq_one, sum_const, nsmul_eq_mul, mul_one, le_refl])

private theorem norm_coefficient_le_zero (bc : ℕ × ℕ) (n : ℕ) (j : ZMod (4 * n + 1)) :
    ‖coefficient bc n j‖ ≤ (coefficient bc n 0).re := by
  rw [coefficient_zero_re]
  simp only [coefficient, norm_mul, norm_char_eq_one, mul_one]
  gcongr
  all_goals exact norm_exponentialSum_le_card _ _ _ _

/-- An absolute-value bound for H3, with a loss of one factor of the number of major frequencies. -/
theorem major_le_card_mul_zero (bc : ℕ × ℕ) (n : ℕ) :
    majorContribution bc n ≤ ((major n).card : ℝ) * (coefficient bc n 0).re := by
  unfold majorContribution
  calc
    _ ≤ ‖∑ j ∈ major n, coefficient bc n j‖ := Complex.re_le_norm _
    _ ≤ ∑ j ∈ major n, ‖coefficient bc n j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ major n, (coefficient bc n 0).re :=
      sum_le_sum fun j _ => norm_coefficient_le_zero bc n j
    _ = _ := by simp [nsmul_eq_mul]

/-- A consequence of H2 and H3 is a square-root lower bound on the true count at each input. -/
theorem sqrt_le_mul_count_of_bounds (bc : ℕ × ℕ) (n : ℕ) (A B : ℝ) (hA : 0 ≤ A)
    (h₂ : (4 * (n : ℝ) + 1) * Real.sqrt n ≤ A * majorContribution bc n)
    (h₃ : -B * majorContribution bc n ≤ (B + 1) * minorContribution bc n) :
    Real.sqrt n ≤ (A * (B + 1)) * (representationCount bc n : ℝ) := by
  have hd : 0 < 4 * (n : ℝ) + 1 := by positivity
  apply (mul_le_mul_iff_right₀ hd).mp
  have hu : majorContribution bc n ≤
      (B + 1) * ((4 * (n : ℝ) + 1) * (representationCount bc n : ℝ)) := by
    rw [← major_add_minor_eq_count]
    nlinarith
  calc
    _ ≤ A * majorContribution bc n := h₂
    _ ≤ A * ((B + 1) * ((4 * (n : ℝ) + 1) * (representationCount bc n : ℝ))) :=
      mul_le_mul_of_nonneg_left hu hA
    _ = _ := by ring

#print axioms major_le_card_mul_zero
#print axioms sqrt_le_mul_count_of_bounds

private def frequencyBand (n q a : ℕ) : Finset (ZMod (4 * n + 1)) :=
  univ.filter fun j => Int.natAbs ((j.val * q : ℕ) - (a * (4 * n + 1) : ℕ) : ℤ) * n ≤
    Nat.log 2 n * (4 * n + 1)

private theorem card_union_of_bands_le {n q : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (hql : q ≤ Nat.log 2 n) :
    ((range (q + 1)).biUnion (frequencyBand n q)).card ≤ 24 * Nat.log 2 n := by
  let L := Nat.log 2 n
  let blockBound := 10 * L / q + 2
  have hband (a : ℕ) : (frequencyBand n q a).card ≤ blockBound := by
    let mid := a * (4 * n + 1)
    let lo := (mid - 5 * L) / q
    let hi := (mid + 5 * L) / q
    have hcard : (frequencyBand n q a).card ≤ (Icc lo hi).card := by
      apply card_le_card_of_injOn (fun j : ZMod (4 * n + 1) => j.val)
      · intro j hj
        change j ∈ frequencyBand n q a at hj
        have hj' := (mem_filter.mp hj).2
        change Int.natAbs ((j.val * q : ℕ) - (mid : ℕ) : ℤ) * n ≤ L * (4 * n + 1) at hj'
        have hh : L * (4 * n + 1) ≤ (5 * L) * n := by
          calc
            _ ≤ L * (5 * n) := Nat.mul_le_mul_left _ (by omega)
            _ = _ := by ring
        have hdist : Int.natAbs ((j.val * q : ℕ) - (mid : ℕ) : ℤ) ≤ 5 * L :=
          Nat.le_of_mul_le_mul_right (hj'.trans hh) hn
        have hb : mid - 5 * L ≤ j.val * q ∧ j.val * q ≤ mid + 5 * L := by
          rcases le_total (j.val * q) mid with ha' | ha'
          · rw [Int.natAbs_natCast_sub_natCast_of_le ha'] at hdist
            omega
          · rw [Int.natAbs_natCast_sub_natCast_of_ge ha'] at hdist
            omega
        change j.val ∈ Icc lo hi
        apply mem_Icc.mpr
        refine ⟨?_, (Nat.le_div_iff_mul_le hq).mpr hb.2⟩
        have := Nat.div_le_div_right (c := q) hb.1
        simpa [lo, Nat.mul_div_cancel _ hq] using this
      · intro j _ k _ h
        exact ZMod.val_injective _ h
    apply hcard.trans
    have hlo := Nat.lt_div_mul_add (a := mid - 5 * L) hq
    have hhi := Nat.div_mul_le_self (mid + 5 * L) q
    change mid - 5 * L < lo * q + q at hlo
    change hi * q ≤ mid + 5 * L at hhi
    rw [Nat.card_Icc]
    by_cases h : hi + 1 ≤ lo
    · simp [Nat.sub_eq_zero_of_le h]
    have hmul : (hi + 1 - lo) * q ≤ 10 * L + 2 * q := by
      rw [Nat.sub_mul, Nat.add_mul, one_mul]
      omega
    have hdiv := (Nat.le_div_iff_mul_le hq).mpr hmul
    simpa [blockBound, Nat.add_mul_div_left, Nat.add_mul_div_right, hq] using hdiv
  have hmul : blockBound * q ≤ 10 * L + 2 * q := by
    dsimp [blockBound]
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  calc
    _ ≤ (range (q + 1)).card * blockBound :=
      card_biUnion_le_card_mul _ _ _ fun a _ => hband a
    _ = (q + 1) * blockBound := by rw [card_range]
    _ ≤ (2 * q) * blockBound := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (blockBound * q) := by ring
    _ ≤ 2 * (10 * L + 2 * q) := Nat.mul_le_mul_left _ hmul
    _ ≤ 24 * L := by omega

/-- Taking account of the spacing within each denominator gives a
quadratic, rather than cubic, bound in the logarithmic cutoff. -/
theorem card_major_le {n : ℕ} (hn : 1 ≤ n) :
    (major n).card ≤ 24 * (Nat.log 2 n) ^ 2 := by
  classical
  let L := Nat.log 2 n
  let bands := (Icc 1 L).biUnion fun q => (range (q + 1)).biUnion (frequencyBand n q)
  have hsub : major n ⊆ bands := by
    intro j hj
    simp only [major, mem_filter, mem_univ, true_and] at hj
    obtain ⟨q, hq, a, ha, h⟩ := hj
    exact mem_biUnion.mpr ⟨q, hq, mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩
  calc
    _ ≤ bands.card := card_le_card hsub
    _ ≤ (Icc 1 L).card * (24 * L) := by
      apply card_biUnion_le_card_mul
      intro q hq
      obtain ⟨hqpos, hql⟩ := mem_Icc.mp hq
      exact card_union_of_bands_le hn hqpos hql
    _ = _ := by simp only [Nat.card_Icc, Nat.add_sub_cancel]; change L * (24 * L) = 24 * L ^ 2; ring

private theorem sextic_scale {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : ℕ, 1 ≤ r ∧ r ^ 6 ≤ n ∧ n < 64 * r ^ 6 := by
  let P := fun r : ℕ => r ^ 6 ≤ n
  let r := Nat.findGreatest P (n + 1)
  have h1 : P 1 := by simpa [P] using hn
  have hr : 1 ≤ r := Nat.le_findGreatest (by omega) h1
  have hfit : r ^ 6 ≤ n := Nat.findGreatest_spec (by omega) h1
  have hr_le : r ≤ n := by
    have := Nat.pow_le_pow_right hr (show 1 ≤ 6 by decide)
    simp only [pow_one] at this
    omega
  have hnext : n < (r + 1) ^ 6 :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P := P)
      (by change r < r + 1; omega) (by omega))
  refine ⟨r, hr, hfit, hnext.trans_le ?_⟩
  have h := Nat.pow_le_pow_left (show r + 1 ≤ 2 * r by omega) 6
  simpa only [mul_pow, show (2 : ℕ)^6 = 64 by decide] using h

private theorem card_triangular_le {n r : ℕ} (h : n < 64 * r ^ 6) :
    (indices n Nat.triangular 1).card ≤ 12 * r ^ 3 := by
  have hsub : indices n Nat.triangular 1 ⊆ Icc 1 (12 * r ^ 3) := by
    intro w hw
    obtain ⟨hwi, hwt⟩ := mem_filter.mp hw
    apply mem_Icc.mpr
    refine ⟨(mem_Icc.mp hwi).1, ?_⟩
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
    unfold Nat.triangular at hwt
    have hp : w * (w + 1) < (n + 1) * 2 :=
      (Nat.div_lt_iff_lt_mul (by decide)).mp (by omega : w * (w + 1) / 2 < n + 1)
    have hn : (n + 1) * 2 ≤ 128 * r ^ 6 := by omega
    nlinarith [Nat.le_mul_self r]
  simpa using card_le_card hsub

private theorem card_weighted_cube_le {a n r : ℕ} (ha : 1 ≤ a) (hr : 1 ≤ r)
    (h : n < 64 * r ^ 6) :
    (indices n (fun x => a * x ^ 3) 0).card ≤ 5 * r ^ 2 := by
  have hsub : indices n (fun x => a * x ^ 3) 0 ⊆ Icc 0 (4 * r ^ 2) := by
    intro x hx
    apply mem_Icc.mpr
    refine ⟨Nat.zero_le _, ?_⟩
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Nat.zero_le _)
    have h₁ : x ^ 3 ≤ a * x ^ 3 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (x ^ 3) ha
    have hx' : a * x ^ 3 ≤ n := (mem_filter.mp hx).2
    nlinarith
  have hc := card_le_card hsub
  simp only [Nat.card_Icc, Nat.sub_zero] at hc
  have hr₂ : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  omega

/-- The zero-frequency bound has the correct scale in the other direction too. -/
theorem zero_frequency_upper {bc : ℕ × ℕ} {n : ℕ}
    (hb : 1 ≤ bc.1) (hc : 1 ≤ bc.2) (hn : 1 ≤ n) :
    (coefficient bc n 0).re ≤ 1500 * (n : ℝ) * Real.sqrt n := by
  obtain ⟨r, hr, hfit, h⟩ := sextic_scale hn
  rw [coefficient_zero_re]
  have h₁ : ((indices n Nat.triangular 1).card : ℝ) ≤ 12 * (r : ℝ)^3 := by
    exact_mod_cast card_triangular_le h
  have h₂ : ((indices n (fun x => x^3) 0).card : ℝ) ≤ 5 * (r : ℝ)^2 := by
    exact_mod_cast (show (indices n (fun x => x^3) 0).card ≤ 5 * r^2 by
      simpa only [one_mul] using card_weighted_cube_le (a := 1) (by decide) hr h)
  have h₃ : ((indices n (fun y => bc.1*y^3) 0).card : ℝ) ≤ 5 * (r : ℝ)^2 := by
    exact_mod_cast card_weighted_cube_le hb hr h
  have h₄ : ((indices n (fun z => bc.2*z^3) 0).card : ℝ) ≤ 5 * (r : ℝ)^2 := by
    exact_mod_cast card_weighted_cube_le hc hr h
  have hN : (r : ℝ)^6 ≤ n := by exact_mod_cast hfit
  have hS : (r : ℝ)^3 ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).2
    nlinarith
  calc
    _ ≤ (12 * (r : ℝ)^3) * (5 * (r : ℝ)^2) * (5 * (r : ℝ)^2) * (5 * (r : ℝ)^2) := by gcongr
    _ = 1500 * (r : ℝ)^6 * (r : ℝ)^3 := by ring
    _ ≤ _ := by gcongr

/-- Absolute-value estimates leave an explicit squared-logarithmic loss. -/
theorem major_le_log_sq_scale {bc : ℕ × ℕ} {n : ℕ}
    (hb : 1 ≤ bc.1) (hc : 1 ≤ bc.2) (hn : 1 ≤ n) :
    majorContribution bc n ≤ 36000 * ((Nat.log 2 n : ℕ) : ℝ)^2 * n * Real.sqrt n := by
  have hm : ((major n).card : ℝ) ≤ 24 * ((Nat.log 2 n : ℕ) : ℝ)^2 := by
    exact_mod_cast card_major_le hn
  have hz : 0 ≤ (coefficient bc n 0).re := by
    rw [coefficient_zero_re]
    positivity
  calc
    _ ≤ ((major n).card : ℝ) * (coefficient bc n 0).re := major_le_card_mul_zero bc n
    _ ≤ (24 * ((Nat.log 2 n : ℕ) : ℝ)^2) * (1500 * (n : ℝ) * Real.sqrt n) :=
      mul_le_mul hm (zero_frequency_upper hb hc hn) hz (by positivity)
    _ = _ := by ring

#print axioms major_le_log_sq_scale
#print axioms card_major_le

end OMA.R_OeisA262880_conjecture_1_R3
