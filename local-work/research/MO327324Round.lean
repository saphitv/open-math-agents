import Mathlib

/-! The trace on the unit sphere of a halfspace cup of the closed unit ball. -/
namespace MO327324Round

open Metric Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open halfspace corresponding to a chordal radius on the sphere. -/
def cap (u : E) (r : ℝ) : Set E :=
  closedBall 0 1 ∩ {x | 1 - r ^ 2 / 2 < ⟪u,x⟫}

theorem cap_subset_ball {u : E} (hu : u ∈ sphere 0 1) {r : ℝ} (hr : 0 < r) :
    cap u r ⊆ ball u r := by
  intro x hx
  obtain ⟨hxb,hinner⟩ := hx
  have hxu : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hxb
  have hun : ‖u‖ = 1 := by simpa [mem_sphere] using hu
  change 1 - r ^ 2 / 2 < ⟪u,x⟫ at hinner
  have hd := norm_sub_sq_real u x
  rw [hun] at hd
  rw [mem_ball,dist_comm,dist_eq_norm]
  nlinarith [sq_le_sq' (by linarith [norm_nonneg x] : -(1:ℝ) ≤ ‖x‖) hxu, norm_nonneg (u-x)]

theorem mem_cap_iff_on_sphere {u x : E} (hu : u ∈ sphere 0 1) (hx : x ∈ sphere 0 1)
    {r : ℝ} (hr : 0 < r) : x ∈ cap u r ↔ x ∈ ball u r := by
  refine ⟨fun h => cap_subset_ball hu hr h,fun hb => ⟨sphere_subset_closedBall hx,?_⟩⟩
  have hx' : ‖x‖ = 1 := by simpa [mem_sphere] using hx
  have hu' : ‖u‖ = 1 := by simpa [mem_sphere] using hu
  rw [mem_ball,dist_comm,dist_eq_norm] at hb
  have hd := norm_sub_sq_real u x
  rw [hx',hu'] at hd
  change 1-r^2/2 < ⟪u,x⟫
  nlinarith [sq_lt_sq' (by linarith [norm_nonneg (u-x)] : -r < ‖u-x‖) hb]

theorem cap_nonempty {u : E} (hu : u ∈ sphere 0 1) {r : ℝ} (hr : 0 < r) :
    (cap u r).Nonempty :=
  ⟨u,(mem_cap_iff_on_sphere hu hu hr).mpr (mem_ball_self hr)⟩

/-- A common radius keeps every cap away from the protected compact subset. -/
theorem exists_safe_radius {K : Set E} (hK : IsCompact K) (hinside : K ⊆ ball 0 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ u ∈ sphere (0:E) 1, ∀ r : ℝ, 0 < r → r < κ → Disjoint (cap u r) K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1,zero_lt_one,fun _ _ _ _ _ => disjoint_empty _⟩
  obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hyn : ‖y‖ < 1 := by simpa [mem_ball] using hinside hy
  refine ⟨1 - ‖y‖,sub_pos.mpr hyn,?_⟩
  intro u hu r hr hκ
  apply disjoint_left.mpr
  intro x hcap hxK
  have hb := cap_subset_ball hu hr hcap
  have hun : ‖u‖ = 1 := by simpa [mem_sphere] using hu
  rw [mem_ball,dist_comm,dist_eq_norm] at hb
  have tri := norm_add_le (u-x) x
  rw [sub_add_cancel,hun] at tri
  have hxy : ‖x‖ ≤ ‖y‖ := hmax hxK
  linarith

/-- Transfer a finite disjoint ball cover to halfspace cups, preserving its exact uncovered set. -/
theorem uncovered_eq {t : Finset E} {r : E → ℝ} (hu : (↑t : Set E) ⊆ sphere 0 1)
    (hr : ∀ u ∈ t, 0 < r u) :
    sphere (0:E) 1 \ (⋃ u ∈ t, cap u (r u)) = sphere 0 1 \ (⋃ u ∈ t, ball u (r u)) := by
  ext x
  simp only [mem_sdiff,mem_iUnion,exists_prop]
  exact and_congr_right fun hx => not_congr <| exists_congr fun u =>
    and_congr_right fun ht => mem_cap_iff_on_sphere (hu ht) hx (hr u ht)

private theorem disjoint_caps {t : Finset E} {r : E → ℝ} (hu : (↑t : Set E) ⊆ sphere 0 1)
    (hr : ∀ u ∈ t, 0 < r u)
    (hd : (↑t : Set E).PairwiseDisjoint (fun u => ball u (r u))) :
    (↑t : Set E).PairwiseDisjoint (fun u => cap u (r u)) :=
  hd.mono_on fun u h => cap_subset_ball (hu h) (hr u h)

variable [MeasurableSpace E]

/-- The covering hypothesis follows from the finite-dimensional Besicovitch theorem for finite Borel measures. -/
theorem round_ball_of_cover (μ : Measure E) {K : Set E} (hK : IsCompact K)
    (hinside : K ⊆ ball 0 1) {ε : ℝ≥0∞}
    (cover : ∀ κ : ℝ, 0 < κ → ∃ (t : Finset E) (r : E → ℝ),
      (↑t : Set E) ⊆ sphere 0 1 ∧ (∀ u ∈ t, 0 < r u ∧ r u < κ) ∧
      (↑t : Set E).PairwiseDisjoint (fun u => ball u (r u)) ∧
      μ (sphere 0 1 \ ⋃ u ∈ t, ball u (r u)) < ε) :
    ∃ (t : Finset E) (r : E → ℝ), (↑t : Set E) ⊆ sphere 0 1 ∧
      (∀ u ∈ t, 0 < r u ∧ Disjoint (cap u (r u)) K) ∧
      (↑t : Set E).PairwiseDisjoint (fun u => cap u (r u)) ∧
      μ (sphere 0 1 \ ⋃ u ∈ t, cap u (r u)) < ε := by
  obtain ⟨κ,hκ,hsafe⟩ := exists_safe_radius hK hinside
  obtain ⟨t,r,hu,hr,hd,hm⟩ := cover κ hκ
  refine ⟨t,r,hu,fun u h => ⟨(hr u h).1,hsafe u (hu h) _ (hr u h).1 (hr u h).2⟩,
    disjoint_caps hu (fun u h => (hr u h).1) hd,?_⟩
  rwa [uncovered_eq hu (fun u h => (hr u h).1)]

/-- Every Borel measure of finite mass on the unit sphere can be approximated
by disjoint cups that avoid any prescribed compact set in the open ball. -/
theorem round_ball [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) (hfin : μ (sphere (0:E) 1) ≠ ∞) {K : Set E}
    (hK : IsCompact K) (hinside : K ⊆ ball 0 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (t : Finset E) (r : E → ℝ), (↑t : Set E) ⊆ sphere 0 1 ∧
      (∀ u ∈ t, 0 < r u ∧ Disjoint (cap u (r u)) K) ∧
      (↑t : Set E).PairwiseDisjoint (fun u => cap u (r u)) ∧
      μ (sphere 0 1 \ ⋃ u ∈ t, cap u (r u)) < ε := by
  have : IsFiniteMeasure (μ.restrict (sphere (0:E) 1)) := isFiniteMeasure_restrict.mpr hfin
  apply round_ball_of_cover μ hK hinside
  intro κ hκ
  obtain ⟨t,r,hu,hr,hd,hm⟩ :=
    MO327324Cover.finite_disjoint_balls (μ.restrict (sphere (0:E) 1))
      Metric.isClosed_sphere.measurableSet hκ hε
  refine ⟨t,r,hu,hr,hd,?_⟩
  rwa [Measure.restrict_apply' Metric.isClosed_sphere.measurableSet,inter_eq_left.mpr sdiff_subset] at hm

theorem round_ball_hausdorff [FiniteDimensional ℝ E] [BorelSpace E] {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {K : Set E}
    (hK : IsCompact K) (hinside : K ⊆ ball 0 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (t : Finset E) (r : E → ℝ), (↑t : Set E) ⊆ sphere 0 1 ∧
      (∀ u ∈ t, 0 < r u ∧ Disjoint (cap u (r u)) K) ∧
      (↑t : Set E).PairwiseDisjoint (fun u => cap u (r u)) ∧
      Measure.hausdorffMeasure (n : ℝ) (sphere (0:E) 1 \ ⋃ u ∈ t, cap u (r u)) < ε :=
  round_ball _ (MO327324Cover.sphere_hausdorffMeasure_lt_top hdim).ne hK hinside hε

end MO327324Round
#print axioms MO327324Round.round_ball_hausdorff
