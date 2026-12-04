import Mathlib

/-!
# Transfinite algorithms

Source: https://mathoverflow.net/questions/356892
Credit: @saphitv

The source asks for examples besides Ford–Fulkerson and metric chip firing.
This candidate starts with any interval `[0,r]` contained in `[0,1]`. At
each step it replaces the right endpoint by half or one third of it.
Endpoint zero is terminal, and a run is extended constantly after termination.
The proposed runtime is `ω` from every positive endpoint: no finite state
is terminal, and the limit state at `ω` is terminal.
-/

namespace OMA.S_mo_356892

open Filter Set
open scoped Topology

noncomputable def factor (b : Bool) : ℝ := if b then 1 / 2 else 1 / 3

noncomputable def run (choose : ℕ → Bool) (r : ℝ) : ℕ → ℝ
  | 0 => r
  | n + 1 => factor (choose n) * run choose r n

theorem main : ∀ (choose : ℕ → Bool) (r : ℝ), r ∈ Icc 0 1 →
    (∀ n, run choose r n ∈ Icc 0 1) ∧
      Tendsto (run choose r) atTop (𝓝 0) ∧
      (0 < r → ∀ n, 0 < run choose r n) := by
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

end OMA.S_mo_356892

#print axioms OMA.S_mo_356892.main
