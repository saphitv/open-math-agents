import Mathlib

namespace OMA.S_mo_315743

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def symHull {d m : ℕ} (v : Fin m → Space d) : Set (Space d) :=
  convexHull ℝ (Set.range v ∪ Set.range (fun i => -v i))

def ContainsBall {d m : ℕ} (v : Fin m → Space d) (t : ℝ) : Prop :=
  Metric.closedBall (0 : Space d) t ⊆ symHull v

noncomputable def unitRows {d m : ℕ} (v : Fin m → Space d) (i : Fin m) : Space d :=
  ‖v i‖⁻¹ • v i

open Set InnerProductSpace

private theorem finite_hull_iff {d : ℕ} {s : Set (Space d)} (hs : s.Finite)
    (hne : s.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    Metric.closedBall (0 : Space d) t ⊆ convexHull ℝ s ↔
      ∀ x : Space d, ∃ v ∈ s, t*‖x‖ ≤ inner ℝ x v := by
  constructor
  · intro h x
    let f := toDual ℝ (Space d) x
    obtain ⟨a,ha,hmax⟩ := s.exists_max_image f hs hne
    refine ⟨a,ha,?_⟩
    by_cases hx : x = 0
    · simp [hx]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let z := (t / ‖x‖) • x
    have hz : z ∈ Metric.closedBall (0 : Space d) t := by
      rw [Metric.mem_closedBall, dist_zero_right]
      simp [z, norm_smul, Real.norm_of_nonneg (div_nonneg ht (norm_nonneg _)), hn]
    have hbound : convexHull ℝ s ⊆ {y | f y ≤ f a} :=
      convexHull_min (fun y hy => hmax y hy) (convex_halfSpace_le f.isLinear (f a))
    have hv : f z ≤ f a := hbound (h hz)
    change inner ℝ x ((t / ‖x‖) • x) ≤ inner ℝ x a at hv
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hv
    convert hv using 1
    field_simp
  · intro h z hz
    by_contra hnot
    obtain ⟨f,c,hc,hz'⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ s)
      (hs.isClosed_convexHull ℝ) hnot
    let x := (toDual ℝ (Space d)).symm f
    obtain ⟨a,ha,hax⟩ := h x
    have hfx (y : Space d) : inner ℝ x y = f y := toDual_symm_apply
    rw [hfx] at hax
    have hza : f z ≤ t * ‖x‖ := by
      rw [← hfx, mul_comm]
      exact (real_inner_le_norm x z).trans
        (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) (norm_nonneg _))
    exact (not_lt_of_ge (hza.trans hax)) (lt_trans (hc a (subset_convexHull ℝ s ha)) hz')

theorem ordinary_iff {d m : ℕ} (v : Fin m → Space d) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    Metric.closedBall (0 : Space d) t ⊆ convexHull ℝ (Set.range v) ↔
      ∀ x : Space d, ∃ i : Fin m, t*‖x‖ ≤ inner ℝ (v i) x := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rw [finite_hull_iff (finite_range v) (range_nonempty v) ht]
  constructor
  · intro h x
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := h x
    exact ⟨i, hi.trans_eq (real_inner_comm _ _)⟩
  · intro h x
    obtain ⟨i, hi⟩ := h x
    exact ⟨v i, ⟨i,rfl⟩, hi.trans_eq (real_inner_comm _ _)⟩

theorem contains_iff {d m : ℕ} (v : Fin m → Space d) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    ContainsBall v t ↔ ∀ x : Space d, ∃ i : Fin m, t*‖x‖ ≤ |inner ℝ (v i) x| := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  unfold ContainsBall symHull
  rw [finite_hull_iff ((finite_range v).union (finite_range _)) ((range_nonempty v).inl) ht]
  constructor
  · intro h x
    obtain ⟨a,ha,hax⟩ := h x
    rcases ha with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨i, hax.trans (by rw [real_inner_comm]; exact le_abs_self _)⟩
    · rw [inner_neg_right, real_inner_comm] at hax
      exact ⟨i, hax.trans (neg_le_abs _)⟩
  · intro h x
    obtain ⟨i, hi⟩ := h x
    rw [real_inner_comm x (v i)] at hi
    rcases le_total 0 (inner ℝ x (v i)) with hp | hn
    · exact ⟨v i, Or.inl ⟨i,rfl⟩, by simpa [abs_of_nonneg hp] using hi⟩
    · exact ⟨-v i, Or.inr ⟨i,rfl⟩, by simpa [abs_of_nonpos hn] using hi⟩

end OMA.S_mo_315743
#print axioms OMA.S_mo_315743.contains_iff
#print axioms OMA.S_mo_315743.ordinary_iff
