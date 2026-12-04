import OMAReductions.ParallelCosetsRankZero

/-!
# Concrete singleton representatives for two rational elliptic curves

Compile the previously checked file `weakbsd-two-rank-zero-curves.lean`
under module name `OMAReductions.ParallelCosetsRankZero`. Its source is
https://github.com/saphitv/open-math-agents/blob/e874e7787a36a5dabb34ecded20d0e2df03d7985/partials/weakbsd-two-rank-zero-curves.lean.
-/
namespace BSDCoverExamples

open BSDLowRank WeierstrassCurve.Affine

private theorem quartic_two (t : ℚ) (ht : t ≠ 0) :
    ∀ P : (quarticCurve t).toAffine.Point, 2 • P = 0 := by
  rintro (_ | ⟨x,y,h⟩)
  · exact nsmul_zero _
  · have hy := quartic_y_zero t x y ht (by simpa [equation_iff, quarticCurve, sub_eq_add_neg] using h.1)
    subst y
    rw [two_nsmul]
    apply Point.add_self_of_Y_eq
    simp [negY, quarticCurve]

private theorem cubic_six (t : ℚ) (ht : t ≠ 0) :
    ∀ P : (cubicCurve t).toAffine.Point, 6 • P = 0 := by
  classical
  let tag : (cubicCurve t).toAffine.Point → Option Bool
    | .zero => none
    | .some _ y _ => some (decide (y=36*t^3))
  have coords {x y : ℚ} (h : (cubicCurve t).toAffine.Nonsingular x y) :=
    cubic_coordinates t x y ht (by simpa [equation_iff, cubicCurve, sub_eq_add_neg] using h.1)
  have inj : Function.Injective tag := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,g⟩) he
    · rfl
    · contradiction
    · contradiction
    · obtain ⟨hx,hy⟩ := coords h
      obtain ⟨hu,hv⟩ := coords g
      simp only [Point.some.injEq]
      refine ⟨hx.trans hu.symm,?_⟩
      have hb : (y=36*t^3) ↔ (v=36*t^3) := by simpa [tag] using he
      have hne : -(36*t^3) ≠ 36*t^3 := by
        intro he
        have h : 36 * t^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
        apply h
        linarith
      rcases hy with hy|hy <;> rcases hv with hv|hv
      · exact hy.trans hv.symm
      · exact (hne (hv.symm.trans (hb.mp hy))).elim
      · exact (hne (hy.symm.trans (hb.mpr hv))).elim
      · exact hy.trans hv.symm
  let _ : Finite (cubicCurve t).toAffine.Point := Finite.of_injective tag inj
  have hcard : Nat.card (cubicCurve t).toAffine.Point ≤ 3 := by
    have h := Nat.card_le_card_of_injective tag inj
    simpa [Nat.card_eq_fintype_card (α := Option Bool)] using h
  have hpos : 0 < Nat.card (cubicCurve t).toAffine.Point := Nat.card_pos
  have hdvd : Nat.card (cubicCurve t).toAffine.Point ∣ 6 := by
    generalize hN : Nat.card (cubicCurve t).toAffine.Point = N at hcard hpos ⊢
    interval_cases N <;> decide
  obtain ⟨k, h⟩ := hdvd
  intro P
  rw [h, Nat.mul_comm, mul_nsmul, card_nsmul_eq_zero']

private theorem card_pow_gt_one (n r : ℕ) (hn : 1 < n) :
    ({0} : Finset ℕ).card < n ^ (r + 2) := by
  simpa using (one_lt_pow₀ hn (show r+2 ≠ 0 by omega))

/-- Modulo three on the congruent-number-two curve, one representative suffices. -/
theorem quartic_cover (t : ℚ) (ht : t ≠ 0) (r : ℕ) :
    ∃ R : Finset (quarticCurve t).toAffine.Point,
      R = {0} ∧ (∀ P, ∃ Q ∈ R, ∃ S, P = Q + 3 • S) ∧ R.card < 3^(r+2) := by
  classical
  refine ⟨{0}, rfl, ?_, ?_⟩
  · intro P
    refine ⟨0, by simp, P, ?_⟩
    calc
      P = 0 + (2 • P + (1:ℕ) • P) := by simp [quartic_two t ht P]
      _ = 0 + 3 • P := by rw [← add_nsmul]
  · simpa only [Finset.card_singleton] using card_pow_gt_one 3 r (by decide)

/-- Modulo seven on the Fermat cubic, one representative suffices. -/
theorem cubic_cover (t : ℚ) (ht : t ≠ 0) (r : ℕ) :
    ∃ R : Finset (cubicCurve t).toAffine.Point,
      R = {0} ∧ (∀ P, ∃ Q ∈ R, ∃ S, P = Q + 7 • S) ∧ R.card < 7^(r+2) := by
  classical
  refine ⟨{0}, rfl, ?_, ?_⟩
  · intro P
    refine ⟨0, by simp, P, ?_⟩
    calc
      P = 0 + (6 • P + (1:ℕ) • P) := by simp [cubic_six t ht P]
      _ = 0 + 7 • P := by rw [← add_nsmul]
  · simpa only [Finset.card_singleton] using card_pow_gt_one 7 r (by decide)

#print axioms quartic_cover
#print axioms cubic_cover
end BSDCoverExamples
