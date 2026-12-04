import Mathlib

namespace OMA.EventualGrowth

open Filter Asymptotics

/-- Integer points where the function should have value 1, with a fixed
extra point to make the distance well-defined for all subsets. -/
def excluded (A : Set ℕ) : Set ℝ :=
  insert (-1) ((fun n : ℕ => (n : ℝ)) '' Aᶜ)

noncomputable def height (A : Set ℕ) (x : ℝ) : ℝ :=
  min 1 (Metric.infDist x (excluded A))

noncomputable def growth (A : Set ℕ) (x : ℝ) : ℝ :=
  1 + max x 0 * height A x

lemma continuous_growth (A : Set ℕ) : Continuous (growth A) :=
  continuous_const.add ((continuous_id.max continuous_const).mul
    (continuous_const.min (Metric.continuous_infDist_pt _)))

lemma growth_pos (A : Set ℕ) (x : ℝ) : 0 < growth A x := by
  have hh : 0 ≤ height A x := le_min zero_le_one Metric.infDist_nonneg
  unfold growth
  linarith [mul_nonneg (le_max_right x 0) hh]

lemma growth_at_nat_mem (A : Set ℕ) (n : ℕ) (hn : n ∈ A) :
    growth A n = 1 + (n : ℝ) := by
  have hh : 1 ≤ Metric.infDist (n : ℝ) (excluded A) := by
    apply (Metric.le_infDist (Set.insert_nonempty _ _)).2
    intro y hy
    rcases hy with rfl | ⟨m, hm, rfl⟩
    · rw [Real.dist_eq]
      exact le_abs.2 (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    · have hnm : m ≠ n := fun e => hm (e.symm ▸ hn)
      rw [Real.dist_eq]
      rcases lt_or_gt_of_ne hnm with h | h
      · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt h)
        exact le_abs.2 (Or.inl (by linarith))
      · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt h)
        exact le_abs.2 (Or.inr (by linarith))
  simp [growth, height, min_eq_left hh]

lemma growth_at_nat_not_mem (A : Set ℕ) (n : ℕ) (hn : n ∉ A) :
    growth A n = 1 := by
  have hm : (n : ℝ) ∈ excluded A := Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩
  simp [growth, height, Metric.infDist_zero_of_mem hm]

lemma growth_eventually_mono {A B : Set ℕ} (N : ℕ)
    (h : ∀ n ≥ N, n ∈ A → n ∈ B) :
    ∀ᶠ x : ℝ in atTop, growth A x ≤ growth B x := by
  filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with x hx
  suffices height A x ≤ height B x from
    add_le_add_right (mul_le_mul_of_nonneg_left this (le_max_right x 0)) _
  apply le_min (min_le_left _ _)
  apply (Metric.le_infDist (Set.insert_nonempty _ _)).2
  intro y hy
  have le_of_excluded (hy' : y ∈ excluded A) : height A x ≤ dist x y :=
    (min_le_right _ _).trans (Metric.infDist_le_dist_of_mem hy')
  rcases hy with rfl | ⟨n, hn, rfl⟩
  · exact le_of_excluded (Set.mem_insert _ _)
  · by_cases hN : N ≤ n
    · exact le_of_excluded (Set.mem_insert_of_mem _ ⟨n, fun ha => hn (h n hN ha), rfl⟩)
    · have hn' : (n : ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hN)
      rw [Real.dist_eq]
      exact (min_le_left _ _).trans (le_abs.2 (Or.inl (by linarith)))

/-- Domination of these everywhere-positive continuous functions is exactly
almost inclusion of their encoded sets. -/
theorem growth_bigO_iff (A B : Set ℕ) :
    (growth A =O[atTop] growth B) ↔ ∃ N : ℕ, ∀ n ≥ N, n ∈ A → n ∈ B := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h.bound
    obtain ⟨K, hK⟩ := eventually_atTop.1 hc
    obtain ⟨N, hN⟩ := exists_nat_gt (max K c)
    refine ⟨N, fun n hn ha => ?_⟩
    by_contra hb
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hKN := (le_max_left K c).trans (hN.le.trans hn')
    have hcn := (le_max_right K c).trans_lt (hN.trans_le hn')
    specialize hK (n : ℝ) hKN
    rw [Real.norm_of_nonneg (growth_pos _ _).le, Real.norm_of_nonneg (growth_pos _ _).le,
      growth_at_nat_mem _ _ ha, growth_at_nat_not_mem _ _ hb, mul_one] at hK
    linarith
  · rintro ⟨N, hN⟩
    apply isBigO_iff.2
    refine ⟨1, (growth_eventually_mono N hN).mono fun x hx => ?_⟩
    simpa [Real.norm_of_nonneg (growth_pos A x).le,
      Real.norm_of_nonneg (growth_pos B x).le] using hx

theorem not_total : ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
    (∀ x, 0 < f x ∧ 0 < g x) ∧ ¬ (f =O[atTop] g) ∧ ¬ (g =O[atTop] f) := by
  let A : Set ℕ := {n | n % 2 = 0}
  let B : Set ℕ := {n | n % 2 = 1}
  refine ⟨growth A, growth B, continuous_growth A, continuous_growth B,
    fun x => ⟨growth_pos A x, growth_pos B x⟩, ?_, ?_⟩
  · intro h
    obtain ⟨N, hN⟩ := (growth_bigO_iff A B).mp h
    have hn := hN (2*N) (by omega) (show 2*N % 2 = 0 by omega)
    change 2*N % 2 = 1 at hn
    omega
  · intro h
    obtain ⟨N, hN⟩ := (growth_bigO_iff B A).mp h
    have hn := hN (2*N+1) (by omega) (show (2*N+1) % 2 = 1 by omega)
    change (2*N+1) % 2 = 0 at hn
    omega

end OMA.EventualGrowth
#print axioms OMA.EventualGrowth.growth_bigO_iff
#print axioms OMA.EventualGrowth.not_total
