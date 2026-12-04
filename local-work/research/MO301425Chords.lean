import Mathlib

namespace OMA.S_mo_301425

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Set E} {f : E → F} {J : E → E →L[ℝ] F} {a b : ℝ}

/-- A uniform upper bound on the derivative bounds each image chord. -/
theorem global_chord_upper (hM : Convex ℝ M)
    (hder : ∀ x ∈ M, HasFDerivWithinAt f (J x) M x)
    (hbound : ∀ x ∈ M, ‖J x‖ ≤ b) {y z : E} (hy : y ∈ M) (hz : z ∈ M) :
    dist (f y) (f z) ≤ b * dist y z := by
  simpa only [dist_eq_norm] using
    hM.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound hz hy

/-- On a sufficiently small convex neighborhood, chords lose at most ε from
the lower stretch bound of the derivative at the center. -/
theorem local_chord_lower (hM : Convex ℝ M)
    (hder : ∀ x ∈ M, HasFDerivWithinAt f (J x) M x)
    (hcont : ContinuousOn J M) (hlo : ∀ x ∈ M, ∀ v : E, a * ‖v‖ ≤ ‖J x v‖)
    {x : E} (hx : x ∈ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ M ∩ U, ∀ z ∈ M ∩ U,
      (a - ε) * dist y z ≤ dist (f y) (f z) := by
  obtain ⟨r, hr, hclose⟩ := Metric.continuousWithinAt_iff.mp (hcont x hx) ε hε
  refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  intro y hy z hz
  have hconv := hM.inter (convex_ball x r)
  have hrest (t) (ht : t ∈ M ∩ Metric.ball x r) :
      HasFDerivWithinAt f (J t) (M ∩ Metric.ball x r) t :=
    (hder t ht.1).mono Set.inter_subset_left
  have hbound (t) (ht : t ∈ M ∩ Metric.ball x r) : ‖J t - J x‖ ≤ ε := by
    simpa only [← dist_eq_norm] using (hclose ht.1 ht.2).le
  have herr := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' hrest hbound hz hy
  have htri := norm_le_norm_add_norm_sub (f y-f z) (J x (y-z))
  simp only [dist_eq_norm]
  nlinarith [hlo x hx (y-z)]

end OMA.S_mo_301425
#print axioms OMA.S_mo_301425.local_chord_lower
#print axioms OMA.S_mo_301425.global_chord_upper
