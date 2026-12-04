import OMAReductions.R_mo_325886_R1

/-! Half-integer gamma normalization of Hucht’s Cauchy-type matrix. -/

open OMA.S_mo_325886 OMA.R_mo_325886_R1

private def w (n : ℕ) : ℚ := ∏ k ∈ Finset.range n, (2*(k : ℚ)+1)/(2*(k+1))

private theorem w_succ (n : ℕ) : w (n+1) = w n * ((2*(n : ℚ)+1)/(2*(n+1))) :=
  Finset.prod_range_succ _ _

private def u (i : ℕ) : ℚ := i + 1/4
private def v (j : ℕ) : ℚ := j + 3/4
private def rowWeight (i : ℕ) : ℚ := w i * u i
private def colWeight (j : ℕ) : ℚ := (2*j+1 : ℚ) * w j

private def kernel (i j : ℕ) : ℚ :=
  rowWeight i * colWeight j / (u i ^ 2 - v j ^ 2)

private def rationalMatrix (M : ℕ) (q : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun i j => (kernel i.val j.val : ℝ) * q^(i.val+j.val+1)

private theorem half_gamma (n : ℕ) :
    Real.Gamma ((n : ℝ)+1/2) = Real.sqrt Real.pi * (w n : ℝ) * Real.Gamma ((n : ℝ)+1) := by
  induction n with
  | zero => simpa [w] using Real.Gamma_one_half_eq
  | succ n ih =>
    push_cast
    rw [show (n : ℝ)+1+1/2 = (n+1/2)+1 by ring,
      Real.Gamma_add_one (s := (n : ℝ)+1/2) (by positivity), ih,
      Real.Gamma_add_one (s := (n : ℝ)+1) (by positivity), w_succ]
    push_cast
    field_simp

theorem OMA.solution : OMA.R_mo_325886_R1.H1 := by
  change ∀ M q, X M q = rationalMatrix M q
  intro M q
  ext i j
  change _ * q^(i.val+j.val+1) = _ * q^(i.val+j.val+1)
  congr 1
  dsimp [X, rationalMatrix, kernel, rowWeight, colWeight, u, v]
  rw [show (i.val : ℝ)+1-1/2 = i.val+1/2 by ring,
      show (j.val : ℝ)+1+1/2 = (j.val+1/2)+1 by ring,
      Real.Gamma_add_one (s := (j.val : ℝ)+1/2) (by positivity), half_gamma, half_gamma]
  push_cast
  have hi := (Real.Gamma_pos_of_pos (by positivity : 0 < (i.val : ℝ)+1)).ne'
  have hj := (Real.Gamma_pos_of_pos (by positivity : 0 < (j.val : ℝ)+1)).ne'
  have hpi := Real.pi_ne_zero
  have hsq := Real.sq_sqrt Real.pi_pos.le
  rw [show (i.val : ℝ)+1-3/4 = i.val+1/4 by ring,
    show (j.val : ℝ)+1-1/4 = j.val+3/4 by ring]
  generalize ((i.val : ℝ)+1/4)^2 - ((j.val : ℝ)+3/4)^2 = d
  by_cases hd : d = 0
  · simp [hd]
  · field_simp
    ring_nf
    rw [hsq]
    ring
