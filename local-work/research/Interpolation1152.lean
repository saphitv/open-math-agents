import Mathlib

open Polynomial Lagrange Finset
open scoped Classical

namespace Interpolation1152

lemma row_decomposition (s : Finset ℝ) (f : ℝ → ℝ) (p : ℝ[X])
    (hp : ∀ x ∈ s, p.eval x = f x) :
    ∃ q : ℝ[X], p = interpolate s id f + nodal s id * q ∧
      q.natDegree = p.natDegree - s.card ∧ (p.natDegree < s.card → q = 0) := by
  classical
  have hr : p %ₘ nodal s id = interpolate s id f := by
    apply eq_interpolate_of_eval_eq f Function.injective_id.injOn
    · simpa using degree_modByMonic_lt p (nodal_monic (s := s) (v := id))
    · intro x hx
      have hn : (nodal s id).eval x = 0 := eval_nodal_at_node (v := id) hx
      simpa [modByMonic_eq_sub_mul_div, hn] using hp x hx
  refine ⟨p /ₘ nodal s id, ?_, ?_, ?_⟩
  · rw [← hr, modByMonic_add_div]
  · simp [natDegree_divByMonic p nodal_monic]
  · intro h
    apply (divByMonic_eq_zero_iff nodal_monic).2
    rw [degree_nodal]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast h)

noncomputable def weight (t : Finset ℝ) (x : ℝ) : ℝ :=
  (∏ y ∈ t.erase x, (x - y))⁻¹

lemma weight_ne_zero (t : Finset ℝ) (x : ℝ) : weight t x ≠ 0 := by
  classical
  apply inv_ne_zero
  exact prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (ne_of_mem_erase hy).symm

lemma top_coeff (t : Finset ℝ) (f : ℝ → ℝ) :
    (interpolate t id f).coeff (t.card - 1) = ∑ x ∈ t, f x * weight t x := by
  classical
  rw [coeff_eq_sum (v := id) Function.injective_id.injOn (degree_interpolate_lt f Function.injective_id.injOn)]
  apply sum_congr rfl
  intro x hx
  rw [eval_interpolate_at_node f Function.injective_id.injOn hx]
  rfl

lemma annihilates (t : Finset ℝ) (p : ℝ[X]) (hd : p.natDegree < t.card - 1) :
    ∑ x ∈ t, p.eval x * weight t x = 0 := by
  have hlt : p.degree < t.card :=
    p.degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < t.card by omega))
  have h : p = interpolate t id (fun x => p.eval x) := eq_interpolate Function.injective_id.injOn hlt
  rw [← top_coeff, ← h]
  exact coeff_eq_zero_of_natDegree_lt hd

lemma error_bound (s t : Finset ℝ) (hst : s ⊆ t) (f : ℝ → ℝ) (p : ℝ[X])
    (hd : p.natDegree < t.card - 1) (hp : ∀ x ∈ s, p.eval x = f x)
    (e : ℝ) (he : ∀ x ∈ t \ s, |f x - p.eval x| ≤ e) :
    |∑ x ∈ t, f x * weight t x| ≤ e * ∑ x ∈ t \ s, |weight t x| := by
  classical
  have hz : ∑ x ∈ s, (f x - p.eval x) * weight t x = 0 :=
    sum_eq_zero fun x hx => by rw [hp x hx, sub_self, zero_mul]
  have hall : ∑ x ∈ t, (f x - p.eval x) * weight t x = ∑ x ∈ t, f x * weight t x := by
    simp_rw [sub_mul, sum_sub_distrib, annihilates t p hd, sub_zero]
  rw [← hall, ← sum_sdiff hst, hz, add_zero, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (he x hx) (abs_nonneg _)


lemma attain (s t : Finset ℝ) (hst : s ⊂ t) (d : ℕ) (ht : t.card = d + 2)
    (f : ℝ → ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ (∀ x ∈ s, p.eval x = f x) ∧
      ∀ x ∈ t \ s, |f x - p.eval x| =
        |∑ y ∈ t, f y * weight t y| / ∑ y ∈ t \ s, |weight t y| := by
  classical
  let A := ∑ x ∈ t, f x * weight t x
  let B := ∑ x ∈ t \ s, |weight t x|
  have hB : 0 < B := sum_pos (fun i _ => abs_pos.mpr (weight_ne_zero t i))
    (sdiff_nonempty_of_card_lt_card (card_lt_card hst))
  let sign (x : ℝ) : ℝ := if weight t x < 0 then -1 else 1
  have hsign x : sign x * weight t x = |weight t x| := by
    dsimp [sign]
    split_ifs with h
    · simp [abs_of_neg h]
    · simp [abs_of_nonneg (le_of_not_gt h)]
  let err (x : ℝ) := if x ∈ t \ s then (A / B) * sign x else 0
  let g (x : ℝ) := f x - err x
  let p := interpolate t id g
  have hev x (hx : x ∈ t) : p.eval x = g x :=
    eval_interpolate_at_node (v := id) g Function.injective_id.injOn hx
  have herr : ∑ x ∈ t, err x * weight t x = A := by
    rw [← sum_sdiff hst.le]
    have hs : ∑ x ∈ s, err x * weight t x = 0 := sum_eq_zero fun x hx => by simp [err, hx]
    rw [hs, add_zero]
    calc
      _ = ∑ x ∈ t \ s, (A / B) * |weight t x| := sum_congr rfl fun x hx => by
        rw [show err x = A / B * sign x from if_pos hx, mul_assoc, hsign]
      _ = (A / B) * B := (mul_sum ..).symm
      _ = A := div_mul_cancel₀ _ hB.ne'
  have hc : p.coeff (t.card - 1) = 0 := by
    rw [show p = interpolate t id g from rfl, top_coeff]
    simp only [g, sub_mul, sum_sub_distrib, herr]
    exact sub_self A
  refine ⟨p, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hle : p.natDegree ≤ t.card - 1 :=
      natDegree_le_of_degree_le (degree_interpolate_le g Function.injective_id.injOn)
    by_contra! h
    have heq : t.card - 1 = p.natDegree := by omega
    rw [heq, coeff_natDegree, leadingCoeff_eq_zero] at hc
    simp [hc] at h
  · rw [hev x (hst.le hx)]
    simp [g, err, hx]
  · rw [hev x (mem_sdiff.mp hx).1]
    simp only [g, sub_sub_cancel, err, if_pos hx, abs_mul, abs_div, abs_of_pos hB]
    by_cases hw : weight t x < 0 <;> simp [sign, hw, A, B]


open Filter MeasureTheory
open scoped Topology

lemma ae_failure_of_compact_tests (s : ℕ → Finset ℝ) (d : ℕ → ℕ)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hbad : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Icc (-1 : ℝ) 1 → volume K ≠ 0 →
      ∀ N : ℕ, ∃ n ≥ N, ∃ t : Finset ℝ, s n ⊆ t ∧ t.card = d n + 2 ∧
        (∀ x ∈ t \ s n, x ∈ K) ∧
        (∑ x ∈ t \ s n, |weight t x|) < |∑ x ∈ t, f x * weight t x|)
    (p : ℕ → ℝ[X]) (hd : ∀ n, 1 ≤ n → (p n).natDegree ≤ d n)
    (hp : ∀ n, ∀ x ∈ s n, (p n).eval x = f x) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (-1 : ℝ) 1),
      ¬ Tendsto (fun n => (p n).eval x) atTop (𝓝 (f x)) := by
  classical
  let K (N : ℕ) := Set.Icc (-1 : ℝ) 1 ∩ ⋂ n ≥ N, {x : ℝ | |f x - (p n).eval x| ≤ 1}
  have hzero N : volume (K N) = 0 := by
    by_contra h
    have hcompact : IsCompact (K N) := isCompact_Icc.inter_right
      (isClosed_iInter fun n => isClosed_iInter fun _ =>
        isClosed_le ((hf.sub (p n).continuous).abs) continuous_const)
    obtain ⟨n, hn, t, hs, hc, hK, hw⟩ :=
      hbad (K N) hcompact Set.inter_subset_left h (max 1 N)
    have hle : (p n).natDegree < t.card - 1 := by
      have := hd n ((le_max_left 1 N).trans hn)
      omega
    have hb := error_bound (s n) t hs f (p n) hle (hp n) 1 (fun x hx => by
      have hmem := (hK x hx).2
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hmem n) ((le_max_right 1 N).trans hn))
    exact (not_lt_of_ge (by simpa using hb)) hw
  have hnull : volume (⋃ N, K N) = 0 := measure_iUnion_null hzero
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx hxI hconv
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv 1 zero_lt_one
  apply hx
  apply Set.mem_iUnion.mpr
  refine ⟨N, hxI, Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_⟩
  simpa only [Set.mem_ofPred_eq, Real.dist_eq, abs_sub_comm] using (hN n hn).le

end Interpolation1152

#print axioms Interpolation1152.row_decomposition
#print axioms Interpolation1152.error_bound
#print axioms Interpolation1152.attain
#print axioms Interpolation1152.ae_failure_of_compact_tests
