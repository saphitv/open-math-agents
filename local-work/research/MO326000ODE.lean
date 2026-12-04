import OMAStatements.S_mo_326000

namespace OMA.S_mo_326000

open Polynomial

lemma amplitude_succ_relation (σ : ℝ) (k j : ℕ) :
    amplitude σ k (j+1) * (2*(j:ℝ)+2) * (2*j+1) =
      -4*((k:ℝ)-j)*(k+σ+1/2+j)*amplitude σ k j := by
  by_cases hj : j ≤ k
  · have hbin : (k.choose (j+1) : ℝ) * (j+1) =
        (k.choose j : ℝ) * ((k:ℝ)-j) := by
      exact_mod_cast (show (k.choose (j+1) : ℝ) * ((j+1:ℕ):ℝ) =
          (k.choose j : ℝ) * ((k-j:ℕ):ℝ) by exact_mod_cast Nat.choose_succ_right_eq k j)
    have hden := (ascPochhammer_pos j (1/2:ℝ) (by norm_num)).ne'
    have hlin : (1/2:ℝ)+j ≠ 0 := by positivity
    simp only [amplitude, ascPochhammer_succ_eval, pow_succ]
    rw [(eq_div_iff (by positivity : (j:ℝ)+1 ≠ 0)).2 hbin]
    field_simp [hden, hlin]
    ring
  · have h0 := Nat.choose_eq_zero_of_lt (show k < j by omega)
    have h1 := Nat.choose_eq_zero_of_lt (show k < j+1 by omega)
    simp [amplitude, h0, h1]

lemma phi_coeff_even (σ : ℝ) (k j : ℕ) :
    (phi σ k).coeff (2*j) = amplitude σ k j := by
  simp only [phi, finsetSum_coeff, coeff_monomial, Nat.mul_right_inj (by decide : (2 : ℕ) ≠ 0)]
  by_cases hj : j ≤ k
  · simp [Finset.mem_range.mpr (show j < k+1 by omega)]
  · simp [Finset.mem_range, show ¬ j < k+1 by omega,
      amplitude, Nat.choose_eq_zero_of_lt (show k < j by omega)]

lemma phi_coeff_odd (σ : ℝ) (k j : ℕ) :
    (phi σ k).coeff (2*j+1) = 0 := by
  simp only [phi, finsetSum_coeff, coeff_monomial]
  apply Finset.sum_eq_zero
  intro i hi
  exact if_neg (by omega)

private lemma coeff_euler_first (p : ℝ[X]) (n : ℕ) :
    (X*p.derivative).coeff n = p.coeff n * n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; rfl

private lemma coeff_euler_second (p : ℝ[X]) (n : ℕ) :
    (X^2*p.derivative.derivative).coeff n = p.coeff n * n * ((n:ℝ)-1) := by
  rcases n with _ | _ | n
  · simp [pow_two, mul_assoc]
  · simp [pow_two, mul_assoc, coeff_X_mul]
  · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative]
    push_cast
    ring

lemma phi_ode (σ : ℝ) (k : ℕ) (x : ℝ) :
    (1-x^2)*((phi σ k).derivative.derivative.eval x) -
      (2*σ+2)*x*((phi σ k).derivative.eval x) +
      (4*(k:ℝ)*(k+σ+1/2))*(phi σ k).eval x = 0 := by
  let p := phi σ k
  have hpoly : p.derivative.derivative - X^2*p.derivative.derivative -
      C (2*σ+2)*(X*p.derivative) + C (4*(k:ℝ)*(k+σ+1/2))*p = 0 := by
    ext n
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_euler_first, coeff_euler_second,
      coeff_derivative, coeff_zero, Nat.cast_add, Nat.cast_one]
    dsimp only [p]
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · have he : n = 2*j := by omega
      have hs : n+1+1 = 2*(j+1) := by omega
      rw [hs, he, phi_coeff_even, phi_coeff_even]
      push_cast
      linear_combination (norm := ring_nf) amplitude_succ_relation σ k j
    · have he : n = 2*j+1 := by omega
      have hs : n+1+1 = 2*(j+1)+1 := by omega
      rw [hs, he, phi_coeff_odd, phi_coeff_odd]
      ring
  have h := congrArg (Polynomial.eval x) hpoly
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_zero, p] at h
  linarith only [h]

end OMA.S_mo_326000
