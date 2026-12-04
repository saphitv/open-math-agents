import Mathlib

namespace OMA.EventualGrowth

open Filter Asymptotics

/-- The rational lower cuts of the absolute values of a function at rational arguments. -/
def trace (f : ℝ → ℝ) : Set (ℚ × ℚ) :=
  {p | (p.2 : ℝ) < ‖f (p.1 : ℝ)‖}

/-- Comparison at infinity is determined by the two countable traces, with
an integer cutoff in the first coordinate and integer scaling in the second. -/
theorem bigO_iff_trace {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (f =O[atTop] g) ↔ ∃ N C : ℕ, 0 < C ∧
      ∀ q r : ℚ, (N : ℚ) < q → (q, (C : ℚ) * r) ∈ trace f → (q, r) ∈ trace g := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h.bound
    obtain ⟨K, hK⟩ := eventually_atTop.1 hc
    obtain ⟨N, hN⟩ := exists_nat_ge K
    obtain ⟨C, hC⟩ := exists_nat_gt (max c 0)
    have Cpos : (0 : ℝ) < C := (le_max_right c 0).trans_lt hC
    refine ⟨N, C, by exact_mod_cast Cpos, ?_⟩
    intro q r hq hr
    change (((C : ℚ) * r : ℚ) : ℝ) < ‖f (q : ℝ)‖ at hr
    push_cast at hr
    have hq' : (N : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hle := (hK _ (hN.trans hq'.le)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left c 0).trans hC.le) (norm_nonneg _))
    exact (mul_lt_mul_iff_of_pos_left Cpos).mp (hr.trans_le hle)
  · rintro ⟨N, C, hC, h⟩
    have Cpos : (0 : ℝ) < C := by exact_mod_cast hC
    have onRat (q : ℚ) (hq : (N : ℝ) < (q : ℝ)) :
        ‖f (q : ℝ)‖ ≤ (C : ℝ) * ‖g (q : ℝ)‖ := by
      by_contra! hbad
      have hgap : ‖g (q : ℝ)‖ < ‖f (q : ℝ)‖ / (C : ℝ) := by
        apply (lt_div_iff₀ Cpos).2
        rwa [mul_comm]
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hgap
      have hp : (q, (C : ℚ) * r) ∈ trace f := by
        change (((C : ℚ) * r : ℚ) : ℝ) < ‖f (q : ℝ)‖
        push_cast
        rw [mul_comm]
        exact (lt_div_iff₀ Cpos).mp hr'
      exact hr.not_ge (h q r (by exact_mod_cast hq) hp).le
    apply isBigO_iff.2
    refine ⟨C, (eventually_gt_atTop (N : ℝ)).mono fun x hx => ?_⟩
    by_contra! hbad
    let U := Set.Ioi (N : ℝ) ∩ {u : ℝ | (C : ℝ) * ‖g u‖ < ‖f u‖}
    have hU : IsOpen U := isOpen_Ioi.inter (isOpen_lt (continuous_const.mul hg.norm) hf.norm)
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨x, hx, hbad⟩
    exact hq.2.not_ge (onRat q hq.1)

/-- A continuous germ on a ray has a globally continuous representative. -/
lemma global_representative {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousOn f (Set.Ioi a)) :
    ∃ F : ℝ → ℝ, Continuous F ∧ f =ᶠ[atTop] F := by
  refine ⟨fun x => f (max x (a + 1)), ?_, ?_⟩
  · exact hf.comp_continuous (continuous_id.max continuous_const)
      (fun x => show a < max x (a+1) from (by linarith : a < a+1).trans_le (le_max_right _ _))
  · filter_upwards [eventually_ge_atTop (a + 1)] with x hx
    exact congrArg f (max_eq_left hx).symm

end OMA.EventualGrowth
#print axioms OMA.EventualGrowth.bigO_iff_trace
#print axioms OMA.EventualGrowth.global_representative
