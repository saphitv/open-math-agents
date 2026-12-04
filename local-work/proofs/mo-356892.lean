import OMAStatements.S_mo_356892

open Filter Set OMA.S_mo_356892
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro choose r hr
  have hf (b : Bool) : 0 < factor b ∧ factor b ≤ 1 / 2 := by
    cases b <;> norm_num [factor]
  have hbound (n : ℕ) : 0 ≤ run choose r n ∧
      run choose r n ≤ r * (1 / 2 : ℝ) ^ n ∧ (0 < r → 0 < run choose r n) := by
    induction n with
    | zero => simpa [run] using hr.1
    | succ n ih =>
      rw [run, pow_succ]
      refine ⟨mul_nonneg (hf _).1.le ih.1, ?_, fun hp => mul_pos (hf _).1 (ih.2.2 hp)⟩
      calc
        _ ≤ (1 / 2 : ℝ) * run choose r n := mul_le_mul_of_nonneg_right (hf _).2 ih.1
        _ ≤ (1 / 2 : ℝ) * (r * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left ih.2.1 (by norm_num)
        _ = _ := by ring
  refine ⟨fun n => ⟨(hbound n).1, (hbound n).2.1.trans ?_⟩, ?_, fun hp n => (hbound n).2.2 hp⟩
  · have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa using mul_le_mul hr.2 hp (by positivity) (zero_le_one : (0 : ℝ) ≤ 1)
  · refine squeeze_zero (fun n => (hbound n).1) (fun n => (hbound n).2.1) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)).const_mul r

